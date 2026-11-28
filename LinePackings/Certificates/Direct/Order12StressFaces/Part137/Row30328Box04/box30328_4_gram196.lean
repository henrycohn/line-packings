module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

/-! # Gram checks for row 30328 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_4_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram195_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_4_gram196_run0 : Option (Grid 12) := box30328_4_gram196_run0Rows.map Grid.ofRows
private theorem box30328_4_gram196_run0_eq : (box30328_4_gram195_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_4_gram196_run0 := by decide +kernel

private theorem box30328_4_gram196_run : box30328_4_gram195_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_4_gram196_run0 :=
  box30328_4_gram196_run0_eq

private def box30328_4_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram196_run0 0 0 0 5 (133852244287610) false).map Grid.toRows)
private def box30328_4_gram196_left : Option (Grid 12) := box30328_4_gram196_leftRows.map Grid.ofRows
private theorem box30328_4_gram196_left_eq : splitChild? row30328Orientation.signs box30328_4_gram196_run0 0 0 0 5 (133852244287610) false = box30328_4_gram196_left := by decide +kernel

private def box30328_4_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram196_run0 0 0 0 5 (133852244287610) true).map Grid.toRows)
private def box30328_4_gram196_right : Option (Grid 12) := box30328_4_gram196_rightRows.map Grid.ofRows
private theorem box30328_4_gram196_right_eq : splitChild? row30328Orientation.signs box30328_4_gram196_run0 0 0 0 5 (133852244287610) true = box30328_4_gram196_right := by decide +kernel

private def box30328_4_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram196_left.bind (run row30328Orientation.signs 3 0x3120b0522150))).map Grid.toRows)
private def box30328_4_gram197_run0 : Option (Grid 12) := box30328_4_gram197_run0Rows.map Grid.ofRows
private theorem box30328_4_gram197_run0_eq : (box30328_4_gram196_left.bind (run row30328Orientation.signs 3 0x3120b0522150)) = box30328_4_gram197_run0 := by decide +kernel

private theorem box30328_4_gram197_run : box30328_4_gram196_left.bind (run row30328Orientation.signs 3 0x3120b0522150) = box30328_4_gram197_run0 :=
  box30328_4_gram197_run0_eq

private def box30328_4_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram197_run0 0 0 0 7 (133852244287610) false).map Grid.toRows)
private def box30328_4_gram197_left : Option (Grid 12) := box30328_4_gram197_leftRows.map Grid.ofRows
private theorem box30328_4_gram197_left_eq : splitChild? row30328Orientation.signs box30328_4_gram197_run0 0 0 0 7 (133852244287610) false = box30328_4_gram197_left := by decide +kernel

private def box30328_4_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram197_run0 0 0 0 7 (133852244287610) true).map Grid.toRows)
private def box30328_4_gram197_right : Option (Grid 12) := box30328_4_gram197_rightRows.map Grid.ofRows
private theorem box30328_4_gram197_right_eq : splitChild? row30328Orientation.signs box30328_4_gram197_run0 0 0 0 7 (133852244287610) true = box30328_4_gram197_right := by decide +kernel

private def box30328_4_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram197_left.bind (run row30328Orientation.signs 14 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0))).map Grid.toRows)
private def box30328_4_gram198_run0 : Option (Grid 12) := box30328_4_gram198_run0Rows.map Grid.ofRows
private theorem box30328_4_gram198_run0_eq : (box30328_4_gram197_left.bind (run row30328Orientation.signs 14 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0)) = box30328_4_gram198_run0 := by decide +kernel

private theorem box30328_4_gram198_run : box30328_4_gram197_left.bind (run row30328Orientation.signs 14 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0) = box30328_4_gram198_run0 :=
  box30328_4_gram198_run0_eq

private def box30328_4_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram198_run0 0 0 5 7 (-181870717206320) false).map Grid.toRows)
private def box30328_4_gram198_left : Option (Grid 12) := box30328_4_gram198_leftRows.map Grid.ofRows
private theorem box30328_4_gram198_left_eq : splitChild? row30328Orientation.signs box30328_4_gram198_run0 0 0 5 7 (-181870717206320) false = box30328_4_gram198_left := by decide +kernel

private def box30328_4_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram198_run0 0 0 5 7 (-181870717206320) true).map Grid.toRows)
private def box30328_4_gram198_right : Option (Grid 12) := box30328_4_gram198_rightRows.map Grid.ofRows
private theorem box30328_4_gram198_right_eq : splitChild? row30328Orientation.signs box30328_4_gram198_run0 0 0 5 7 (-181870717206320) true = box30328_4_gram198_right := by decide +kernel

private def box30328_4_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram198_left.bind (run row30328Orientation.signs 32 0x7063605263b865838653637265b032a063b853b772b565a2a372a072a6b032a0b3708650b25072b5b073a372b0526052a051a1b0b3a032a0b210b073b3a26572a372a072b052327072b5b2a5ba75))).map Grid.toRows)
private def box30328_4_gram199_run0 : Option (Grid 12) := box30328_4_gram199_run0Rows.map Grid.ofRows
private theorem box30328_4_gram199_run0_eq : (box30328_4_gram198_left.bind (run row30328Orientation.signs 32 0x7063605263b865838653637265b032a063b853b772b565a2a372a072a6b032a0b3708650b25072b5b073a372b0526052a051a1b0b3a032a0b210b073b3a26572a372a072b052327072b5b2a5ba75)) = box30328_4_gram199_run0 := by decide +kernel

private def box30328_4_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram199_run0.bind (run row30328Orientation.signs 7 0x7063605263b865838653637265b0))).map Grid.toRows)
private def box30328_4_gram199_run32 : Option (Grid 12) := box30328_4_gram199_run32Rows.map Grid.ofRows
private theorem box30328_4_gram199_run32_eq : (box30328_4_gram199_run0.bind (run row30328Orientation.signs 7 0x7063605263b865838653637265b0)) = box30328_4_gram199_run32 := by decide +kernel

private theorem box30328_4_gram199_run : box30328_4_gram198_left.bind (run row30328Orientation.signs 39 0x7063605263b865838653637265b032a063b853b772b565a2a372a072a6b032a0b3708650b25072b5b073a372b0526052a051a1b0b3a032a0b210b073b3a26572a372a072b052327072b5b2a5ba75) = box30328_4_gram199_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x7063605263b865838653637265b032a063b853b772b565a2a372a072a6b032a0b3708650b25072b5b073a372b0526052a051a1b0b3a032a0b210b073b3a26572a372a072b052327072b5b2a5ba75 box30328_4_gram199_run0_eq (box30328_4_gram199_run32_eq)

def box30328_4_gram199 : Tree 12 := .close 39 0x7063605263b865838653637265b032a063b853b772b565a2a372a072a6b032a0b3708650b25072b5b073a372b0526052a051a1b0b3a032a0b210b073b3a26572a372a072b052327072b5b2a5ba75
private theorem box30328_4_gram199_checked : box30328_4_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram198_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram199_run (by decide +kernel)

private def box30328_4_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram198_right.bind (run row30328Orientation.signs 32 0x63b831a58053a37286505320321031a5807387536572a37260725320321031b772b5b250713053b731b771a5b073a1b0b370713031b771a5b073a1b071b0b3a071a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052a051a1b0b3a03270b21072b5b073b052b3a0b210b073a372a072b052b3a072a03270b210b073a372a072b3a072a0b073b3a2a372a072b052a0513270a1b5b2a5ba7572a0))).map Grid.toRows)
private def box30328_4_gram200_run0 : Option (Grid 12) := box30328_4_gram200_run0Rows.map Grid.ofRows
private theorem box30328_4_gram200_run0_eq : (box30328_4_gram198_right.bind (run row30328Orientation.signs 32 0x63b831a58053a37286505320321031a5807387536572a37260725320321031b772b5b250713053b731b771a5b073a1b0b370713031b771a5b073a1b071b0b3a071a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052a051a1b0b3a03270b21072b5b073b052b3a0b210b073a372a072b052b3a072a03270b210b073a372a072b3a072a0b073b3a2a372a072b052a0513270a1b5b2a5ba7572a0)) = box30328_4_gram200_run0 := by decide +kernel

private def box30328_4_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram200_run0.bind (run row30328Orientation.signs 32 0x63b831a58053a37286505320321031a5807387536572a37260725320321031b772b5b250713053b731b771a5b073a1b0b370713031b771a5b073a1b071b0b3a071a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052a051a1b0))).map Grid.toRows)
private def box30328_4_gram200_run32 : Option (Grid 12) := box30328_4_gram200_run32Rows.map Grid.ofRows
private theorem box30328_4_gram200_run32_eq : (box30328_4_gram200_run0.bind (run row30328Orientation.signs 32 0x63b831a58053a37286505320321031a5807387536572a37260725320321031b772b5b250713053b731b771a5b073a1b0b370713031b771a5b073a1b071b0b3a071a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052a051a1b0)) = box30328_4_gram200_run32 := by decide +kernel

private def box30328_4_gram200_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram200_run32.bind (run row30328Orientation.signs 17 0x63b831a58053a37286505320321031a5807387536572a37260725320321031b772b5))).map Grid.toRows)
private def box30328_4_gram200_run64 : Option (Grid 12) := box30328_4_gram200_run64Rows.map Grid.ofRows
private theorem box30328_4_gram200_run64_eq : (box30328_4_gram200_run32.bind (run row30328Orientation.signs 17 0x63b831a58053a37286505320321031a5807387536572a37260725320321031b772b5)) = box30328_4_gram200_run64 := by decide +kernel

private theorem box30328_4_gram200_run : box30328_4_gram198_right.bind (run row30328Orientation.signs 81 0x63b831a58053a37286505320321031a5807387536572a37260725320321031b772b5b250713053b731b771a5b073a1b0b370713031b771a5b073a1b071b0b3a071a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052a051a1b0b3a03270b21072b5b073b052b3a0b210b073a372a072b052b3a072a03270b210b073a372a072b3a072a0b073b3a2a372a072b052a0513270a1b5b2a5ba7572a0) = box30328_4_gram200_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x63b831a58053a37286505320321031a5807387536572a37260725320321031b772b5b250713053b731b771a5b073a1b0b370713031b771a5b073a1b071b0b3a071a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052a051a1b0b3a03270b21072b5b073b052b3a0b210b073a372a072b052b3a072a03270b210b073a372a072b3a072a0b073b3a2a372a072b052a0513270a1b5b2a5ba7572a0 box30328_4_gram200_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x63b831a58053a37286505320321031a5807387536572a37260725320321031b772b5b250713053b731b771a5b073a1b0b370713031b771a5b073a1b071b0b3a071a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052a051a1b0 box30328_4_gram200_run32_eq (box30328_4_gram200_run64_eq))

private def box30328_4_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram200_run64 0 0 0 5 (122042372851237) false).map Grid.toRows)
private def box30328_4_gram200_left : Option (Grid 12) := box30328_4_gram200_leftRows.map Grid.ofRows
private theorem box30328_4_gram200_left_eq : splitChild? row30328Orientation.signs box30328_4_gram200_run64 0 0 0 5 (122042372851237) false = box30328_4_gram200_left := by decide +kernel

private def box30328_4_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram200_run64 0 0 0 5 (122042372851237) true).map Grid.toRows)
private def box30328_4_gram200_right : Option (Grid 12) := box30328_4_gram200_rightRows.map Grid.ofRows
private theorem box30328_4_gram200_right_eq : splitChild? row30328Orientation.signs box30328_4_gram200_run64 0 0 0 5 (122042372851237) true = box30328_4_gram200_right := by decide +kernel

private def box30328_4_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram200_left.bind (run row30328Orientation.signs 12 0x6532321063b865838653637265b086503150215053203210))).map Grid.toRows)
private def box30328_4_gram201_run0 : Option (Grid 12) := box30328_4_gram201_run0Rows.map Grid.ofRows
private theorem box30328_4_gram201_run0_eq : (box30328_4_gram200_left.bind (run row30328Orientation.signs 12 0x6532321063b865838653637265b086503150215053203210)) = box30328_4_gram201_run0 := by decide +kernel

private theorem box30328_4_gram201_run : box30328_4_gram200_left.bind (run row30328Orientation.signs 12 0x6532321063b865838653637265b086503150215053203210) = box30328_4_gram201_run0 :=
  box30328_4_gram201_run0_eq

def box30328_4_gram201 : Tree 12 := .close 12 0x6532321063b865838653637265b086503150215053203210
private theorem box30328_4_gram201_checked : box30328_4_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram200_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram201_run (by decide +kernel)

private def box30328_4_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram200_right.bind (run row30328Orientation.signs 13 0x658385638653637265325310321063b865b28650b25031502150))).map Grid.toRows)
private def box30328_4_gram202_run0 : Option (Grid 12) := box30328_4_gram202_run0Rows.map Grid.ofRows
private theorem box30328_4_gram202_run0_eq : (box30328_4_gram200_right.bind (run row30328Orientation.signs 13 0x658385638653637265325310321063b865b28650b25031502150)) = box30328_4_gram202_run0 := by decide +kernel

private theorem box30328_4_gram202_run : box30328_4_gram200_right.bind (run row30328Orientation.signs 13 0x658385638653637265325310321063b865b28650b25031502150) = box30328_4_gram202_run0 :=
  box30328_4_gram202_run0_eq

def box30328_4_gram202 : Tree 12 := .close 13 0x658385638653637265325310321063b865b28650b25031502150
private theorem box30328_4_gram202_checked : box30328_4_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram200_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram202_run (by decide +kernel)

def box30328_4_gram200 : Tree 12 := .split 81 0x63b831a58053a37286505320321031a5807387536572a37260725320321031b772b5b250713053b731b771a5b073a1b0b370713031b771a5b073a1b071b0b3a071a5b073a372a072b052a051a1b0b3a03270b21072b5b073a372a072b052a051a1b0b3a03270b21072b5b073b052b3a0b210b073a372a072b052b3a072a03270b210b073a372a072b3a072a0b073b3a2a372a072b052a0513270a1b5b2a5ba7572a0 0 5 (122042372851237) box30328_4_gram201 box30328_4_gram202
private theorem box30328_4_gram200_checked : box30328_4_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram198_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram200_run box30328_4_gram200_left_eq box30328_4_gram200_right_eq box30328_4_gram201_checked box30328_4_gram202_checked

def box30328_4_gram198 : Tree 12 := .split 14 0xa07272a0a07272a0a07272a0a07272a0a07272a0a07272a0a07272a0 5 7 (-181870717206320) box30328_4_gram199 box30328_4_gram200
private theorem box30328_4_gram198_checked : box30328_4_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram197_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram198_run box30328_4_gram198_left_eq box30328_4_gram198_right_eq box30328_4_gram199_checked box30328_4_gram200_checked

private def box30328_4_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram197_right.bind (run row30328Orientation.signs 32 0x652060b86587b08780b68765b0738073607370637562b052605287b0b3a0865087306520b21063b880b6b07360736572a072b0526052b3a072a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_4_gram203_run0 : Option (Grid 12) := box30328_4_gram203_run0Rows.map Grid.ofRows
private theorem box30328_4_gram203_run0_eq : (box30328_4_gram197_right.bind (run row30328Orientation.signs 32 0x652060b86587b08780b68765b0738073607370637562b052605287b0b3a0865087306520b21063b880b6b07360736572a072b0526052b3a072a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230)) = box30328_4_gram203_run0 := by decide +kernel

private def box30328_4_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram203_run0.bind (run row30328Orientation.signs 21 0x652060b86587b08780b68765b0738073607370637562b052605287b0b3a0865087306520b21063b880b6))).map Grid.toRows)
private def box30328_4_gram203_run32 : Option (Grid 12) := box30328_4_gram203_run32Rows.map Grid.ofRows
private theorem box30328_4_gram203_run32_eq : (box30328_4_gram203_run0.bind (run row30328Orientation.signs 21 0x652060b86587b08780b68765b0738073607370637562b052605287b0b3a0865087306520b21063b880b6)) = box30328_4_gram203_run32 := by decide +kernel

private theorem box30328_4_gram203_run : box30328_4_gram197_right.bind (run row30328Orientation.signs 53 0x652060b86587b08780b68765b0738073607370637562b052605287b0b3a0865087306520b21063b880b6b07360736572a072b0526052b3a072a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230) = box30328_4_gram203_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x652060b86587b08780b68765b0738073607370637562b052605287b0b3a0865087306520b21063b880b6b07360736572a072b0526052b3a072a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230 box30328_4_gram203_run0_eq (box30328_4_gram203_run32_eq)

def box30328_4_gram203 : Tree 12 := .close 53 0x652060b86587b08780b68765b0738073607370637562b052605287b0b3a0865087306520b21063b880b6b07360736572a072b0526052b3a072a08650b21063b8b0736572a372a072b0526052b3a072a08650b2a7b0a5a07380736572a3726372a0726072327072507230
private theorem box30328_4_gram203_checked : box30328_4_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram197_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram203_run (by decide +kernel)

def box30328_4_gram197 : Tree 12 := .split 3 0x3120b0522150 0 7 (133852244287610) box30328_4_gram198 box30328_4_gram203
private theorem box30328_4_gram197_checked : box30328_4_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram196_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram197_run box30328_4_gram197_left_eq box30328_4_gram197_right_eq box30328_4_gram198_checked box30328_4_gram203_checked

private def box30328_4_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram196_right.bind (run row30328Orientation.signs 2 0x61522150))).map Grid.toRows)
private def box30328_4_gram204_run0 : Option (Grid 12) := box30328_4_gram204_run0Rows.map Grid.ofRows
private theorem box30328_4_gram204_run0_eq : (box30328_4_gram196_right.bind (run row30328Orientation.signs 2 0x61522150)) = box30328_4_gram204_run0 := by decide +kernel

private theorem box30328_4_gram204_run : box30328_4_gram196_right.bind (run row30328Orientation.signs 2 0x61522150) = box30328_4_gram204_run0 :=
  box30328_4_gram204_run0_eq

private def box30328_4_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram204_run0 0 0 0 7 (133852244287610) false).map Grid.toRows)
private def box30328_4_gram204_left : Option (Grid 12) := box30328_4_gram204_leftRows.map Grid.ofRows
private theorem box30328_4_gram204_left_eq : splitChild? row30328Orientation.signs box30328_4_gram204_run0 0 0 0 7 (133852244287610) false = box30328_4_gram204_left := by decide +kernel

private def box30328_4_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram204_run0 0 0 0 7 (133852244287610) true).map Grid.toRows)
private def box30328_4_gram204_right : Option (Grid 12) := box30328_4_gram204_rightRows.map Grid.ofRows
private theorem box30328_4_gram204_right_eq : splitChild? row30328Orientation.signs box30328_4_gram204_run0 0 0 0 7 (133852244287610) true = box30328_4_gram204_right := by decide +kernel

private def box30328_4_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram204_left.bind (run row30328Orientation.signs 2 0xb0523270))).map Grid.toRows)
private def box30328_4_gram205_run0 : Option (Grid 12) := box30328_4_gram205_run0Rows.map Grid.ofRows
private theorem box30328_4_gram205_run0_eq : (box30328_4_gram204_left.bind (run row30328Orientation.signs 2 0xb0523270)) = box30328_4_gram205_run0 := by decide +kernel

private theorem box30328_4_gram205_run : box30328_4_gram204_left.bind (run row30328Orientation.signs 2 0xb0523270) = box30328_4_gram205_run0 :=
  box30328_4_gram205_run0_eq

private def box30328_4_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram205_run0 0 0 5 7 (-181870717206320) false).map Grid.toRows)
private def box30328_4_gram205_left : Option (Grid 12) := box30328_4_gram205_leftRows.map Grid.ofRows
private theorem box30328_4_gram205_left_eq : splitChild? row30328Orientation.signs box30328_4_gram205_run0 0 0 5 7 (-181870717206320) false = box30328_4_gram205_left := by decide +kernel

private def box30328_4_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram205_run0 0 0 5 7 (-181870717206320) true).map Grid.toRows)
private def box30328_4_gram205_right : Option (Grid 12) := box30328_4_gram205_rightRows.map Grid.ofRows
private theorem box30328_4_gram205_right_eq : splitChild? row30328Orientation.signs box30328_4_gram205_run0 0 0 5 7 (-181870717206320) true = box30328_4_gram205_right := by decide +kernel

private def box30328_4_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram205_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_4_gram206_run0 : Option (Grid 12) := box30328_4_gram206_run0Rows.map Grid.ofRows
private theorem box30328_4_gram206_run0_eq : (box30328_4_gram205_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_4_gram206_run0 := by decide +kernel

private theorem box30328_4_gram206_run : box30328_4_gram205_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_4_gram206_run0 :=
  box30328_4_gram206_run0_eq

def box30328_4_gram206 : Tree 12 := .close 1 0x7150
private theorem box30328_4_gram206_checked : box30328_4_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram205_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram206_run (by decide +kernel)

private def box30328_4_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram205_right.bind (run row30328Orientation.signs 32 0x53b7a3726052b3a032a06572a37272b5a1b0b2a032a0a0b571a5b073a372b052b3a0b2a032a072b5a0b5a372b052a051a1b0b2a072a032a0a0b5a372b052b2a072a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_4_gram207_run0 : Option (Grid 12) := box30328_4_gram207_run0Rows.map Grid.ofRows
private theorem box30328_4_gram207_run0_eq : (box30328_4_gram205_right.bind (run row30328Orientation.signs 32 0x53b7a3726052b3a032a06572a37272b5a1b0b2a032a0a0b571a5b073a372b052b3a0b2a032a072b5a0b5a372b052a051a1b0b2a072a032a0a0b5a372b052b2a072a0a0b5b0a5ba75)) = box30328_4_gram207_run0 := by decide +kernel

private def box30328_4_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram207_run0.bind (run row30328Orientation.signs 4 0x53b7a3726052b3a0))).map Grid.toRows)
private def box30328_4_gram207_run32 : Option (Grid 12) := box30328_4_gram207_run32Rows.map Grid.ofRows
private theorem box30328_4_gram207_run32_eq : (box30328_4_gram207_run0.bind (run row30328Orientation.signs 4 0x53b7a3726052b3a0)) = box30328_4_gram207_run32 := by decide +kernel

private theorem box30328_4_gram207_run : box30328_4_gram205_right.bind (run row30328Orientation.signs 36 0x53b7a3726052b3a032a06572a37272b5a1b0b2a032a0a0b571a5b073a372b052b3a0b2a032a072b5a0b5a372b052a051a1b0b2a072a032a0a0b5a372b052b2a072a0a0b5b0a5ba75) = box30328_4_gram207_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x53b7a3726052b3a032a06572a37272b5a1b0b2a032a0a0b571a5b073a372b052b3a0b2a032a072b5a0b5a372b052a051a1b0b2a072a032a0a0b5a372b052b2a072a0a0b5b0a5ba75 box30328_4_gram207_run0_eq (box30328_4_gram207_run32_eq)

private def box30328_4_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram207_run32 0 0 0 5 (145662115723982) false).map Grid.toRows)
private def box30328_4_gram207_left : Option (Grid 12) := box30328_4_gram207_leftRows.map Grid.ofRows
private theorem box30328_4_gram207_left_eq : splitChild? row30328Orientation.signs box30328_4_gram207_run32 0 0 0 5 (145662115723982) false = box30328_4_gram207_left := by decide +kernel

private def box30328_4_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram207_run32 0 0 0 5 (145662115723982) true).map Grid.toRows)
private def box30328_4_gram207_right : Option (Grid 12) := box30328_4_gram207_rightRows.map Grid.ofRows
private theorem box30328_4_gram207_right_eq : splitChild? row30328Orientation.signs box30328_4_gram207_run32 0 0 0 5 (145662115723982) true = box30328_4_gram207_right := by decide +kernel

private def box30328_4_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram207_left.bind (run row30328Orientation.signs 32 0x60b880b686738073876286a063b882b672b5a8538253a672a3726372a8b0b2a032a08650a8b780738753a253a372605286b165a032a08150531080738753a2536572a3726172a6b072a032a03170713031205310a0b53172b052a05132a021508230))).map Grid.toRows)
private def box30328_4_gram208_run0 : Option (Grid 12) := box30328_4_gram208_run0Rows.map Grid.ofRows
private theorem box30328_4_gram208_run0_eq : (box30328_4_gram207_left.bind (run row30328Orientation.signs 32 0x60b880b686738073876286a063b882b672b5a8538253a672a3726372a8b0b2a032a08650a8b780738753a253a372605286b165a032a08150531080738753a2536572a3726172a6b072a032a03170713031205310a0b53172b052a05132a021508230)) = box30328_4_gram208_run0 := by decide +kernel

private def box30328_4_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram208_run0.bind (run row30328Orientation.signs 17 0x60b880b686738073876286a063b882b672b5a8538253a672a3726372a8b0b2a032a0))).map Grid.toRows)
private def box30328_4_gram208_run32 : Option (Grid 12) := box30328_4_gram208_run32Rows.map Grid.ofRows
private theorem box30328_4_gram208_run32_eq : (box30328_4_gram208_run0.bind (run row30328Orientation.signs 17 0x60b880b686738073876286a063b882b672b5a8538253a672a3726372a8b0b2a032a0)) = box30328_4_gram208_run32 := by decide +kernel

private theorem box30328_4_gram208_run : box30328_4_gram207_left.bind (run row30328Orientation.signs 49 0x60b880b686738073876286a063b882b672b5a8538253a672a3726372a8b0b2a032a08650a8b780738753a253a372605286b165a032a08150531080738753a2536572a3726172a6b072a032a03170713031205310a0b53172b052a05132a021508230) = box30328_4_gram208_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x60b880b686738073876286a063b882b672b5a8538253a672a3726372a8b0b2a032a08650a8b780738753a253a372605286b165a032a08150531080738753a2536572a3726172a6b072a032a03170713031205310a0b53172b052a05132a021508230 box30328_4_gram208_run0_eq (box30328_4_gram208_run32_eq)

def box30328_4_gram208 : Tree 12 := .close 49 0x60b880b686738073876286a063b882b672b5a8538253a672a3726372a8b0b2a032a08650a8b780738753a253a372605286b165a032a08150531080738753a2536572a3726172a6b072a032a03170713031205310a0b53172b052a05132a021508230
private theorem box30328_4_gram208_checked : box30328_4_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram207_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram208_run (by decide +kernel)

private def box30328_4_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram207_right.bind (run row30328Orientation.signs 32 0x768386738762873286a032a0873082b686738073a85387538253a3726372805232a0a83063b853b782b672b58673a253a37263728052b3a0b2a032a063b882b68753a2538253a37232a0865053b772b580738753a2536572a372605286b165a0b3a0b2a032a0815053b772b5a0b5b0a580738753a372b0526052a051a6b0a1b0b3a0b2a032a0823065205310a0b5b0a5807387536572a37261723172b0526052a05132a0725021506520))).map Grid.toRows)
private def box30328_4_gram209_run0 : Option (Grid 12) := box30328_4_gram209_run0Rows.map Grid.ofRows
private theorem box30328_4_gram209_run0_eq : (box30328_4_gram207_right.bind (run row30328Orientation.signs 32 0x768386738762873286a032a0873082b686738073a85387538253a3726372805232a0a83063b853b782b672b58673a253a37263728052b3a0b2a032a063b882b68753a2538253a37232a0865053b772b580738753a2536572a372605286b165a0b3a0b2a032a0815053b772b5a0b5b0a580738753a372b0526052a051a6b0a1b0b3a0b2a032a0823065205310a0b5b0a5807387536572a37261723172b0526052a05132a0725021506520)) = box30328_4_gram209_run0 := by decide +kernel

private def box30328_4_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram209_run0.bind (run row30328Orientation.signs 32 0x768386738762873286a032a0873082b686738073a85387538253a3726372805232a0a83063b853b782b672b58673a253a37263728052b3a0b2a032a063b882b68753a2538253a37232a0865053b772b580738753a2536572a372605286b165a0b3a0b2a032a0815053b7))).map Grid.toRows)
private def box30328_4_gram209_run32 : Option (Grid 12) := box30328_4_gram209_run32Rows.map Grid.ofRows
private theorem box30328_4_gram209_run32_eq : (box30328_4_gram209_run0.bind (run row30328Orientation.signs 32 0x768386738762873286a032a0873082b686738073a85387538253a3726372805232a0a83063b853b782b672b58673a253a37263728052b3a0b2a032a063b882b68753a2538253a37232a0865053b772b580738753a2536572a372605286b165a0b3a0b2a032a0815053b7)) = box30328_4_gram209_run32 := by decide +kernel

private def box30328_4_gram209_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram209_run32.bind (run row30328Orientation.signs 21 0x768386738762873286a032a0873082b686738073a85387538253a3726372805232a0a83063b853b782b6))).map Grid.toRows)
private def box30328_4_gram209_run64 : Option (Grid 12) := box30328_4_gram209_run64Rows.map Grid.ofRows
private theorem box30328_4_gram209_run64_eq : (box30328_4_gram209_run32.bind (run row30328Orientation.signs 21 0x768386738762873286a032a0873082b686738073a85387538253a3726372805232a0a83063b853b782b6)) = box30328_4_gram209_run64 := by decide +kernel

private theorem box30328_4_gram209_run : box30328_4_gram207_right.bind (run row30328Orientation.signs 85 0x768386738762873286a032a0873082b686738073a85387538253a3726372805232a0a83063b853b782b672b58673a253a37263728052b3a0b2a032a063b882b68753a2538253a37232a0865053b772b580738753a2536572a372605286b165a0b3a0b2a032a0815053b772b5a0b5b0a580738753a372b0526052a051a6b0a1b0b3a0b2a032a0823065205310a0b5b0a5807387536572a37261723172b0526052a05132a0725021506520) = box30328_4_gram209_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x768386738762873286a032a0873082b686738073a85387538253a3726372805232a0a83063b853b782b672b58673a253a37263728052b3a0b2a032a063b882b68753a2538253a37232a0865053b772b580738753a2536572a372605286b165a0b3a0b2a032a0815053b772b5a0b5b0a580738753a372b0526052a051a6b0a1b0b3a0b2a032a0823065205310a0b5b0a5807387536572a37261723172b0526052a05132a0725021506520 box30328_4_gram209_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x768386738762873286a032a0873082b686738073a85387538253a3726372805232a0a83063b853b782b672b58673a253a37263728052b3a0b2a032a063b882b68753a2538253a37232a0865053b772b580738753a2536572a372605286b165a0b3a0b2a032a0815053b7 box30328_4_gram209_run32_eq (box30328_4_gram209_run64_eq))

def box30328_4_gram209 : Tree 12 := .close 85 0x768386738762873286a032a0873082b686738073a85387538253a3726372805232a0a83063b853b782b672b58673a253a37263728052b3a0b2a032a063b882b68753a2538253a37232a0865053b772b580738753a2536572a372605286b165a0b3a0b2a032a0815053b772b5a0b5b0a580738753a372b0526052a051a6b0a1b0b3a0b2a032a0823065205310a0b5b0a5807387536572a37261723172b0526052a05132a0725021506520
private theorem box30328_4_gram209_checked : box30328_4_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram207_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram209_run (by decide +kernel)

def box30328_4_gram207 : Tree 12 := .split 36 0x53b7a3726052b3a032a06572a37272b5a1b0b2a032a0a0b571a5b073a372b052b3a0b2a032a072b5a0b5a372b052a051a1b0b2a072a032a0a0b5a372b052b2a072a0a0b5b0a5ba75 0 5 (145662115723982) box30328_4_gram208 box30328_4_gram209
private theorem box30328_4_gram207_checked : box30328_4_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram205_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram207_run box30328_4_gram207_left_eq box30328_4_gram207_right_eq box30328_4_gram208_checked box30328_4_gram209_checked

def box30328_4_gram205 : Tree 12 := .split 2 0xb0523270 5 7 (-181870717206320) box30328_4_gram206 box30328_4_gram207
private theorem box30328_4_gram205_checked : box30328_4_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram204_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram205_run box30328_4_gram205_left_eq box30328_4_gram205_right_eq box30328_4_gram206_checked box30328_4_gram207_checked

private def box30328_4_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram204_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_4_gram210_run0 : Option (Grid 12) := box30328_4_gram210_run0Rows.map Grid.ofRows
private theorem box30328_4_gram210_run0_eq : (box30328_4_gram204_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_4_gram210_run0 := by decide +kernel

private theorem box30328_4_gram210_run : box30328_4_gram204_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_4_gram210_run0 :=
  box30328_4_gram210_run0_eq

def box30328_4_gram210 : Tree 12 := .close 1 0x7150
private theorem box30328_4_gram210_checked : box30328_4_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram204_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram210_run (by decide +kernel)

def box30328_4_gram204 : Tree 12 := .split 2 0x61522150 0 7 (133852244287610) box30328_4_gram205 box30328_4_gram210
private theorem box30328_4_gram204_checked : box30328_4_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram196_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram204_run box30328_4_gram204_left_eq box30328_4_gram204_right_eq box30328_4_gram205_checked box30328_4_gram210_checked

def box30328_4_gram196 : Tree 12 := .split 2 0xb2a5ba75 0 5 (133852244287610) box30328_4_gram197 box30328_4_gram204
theorem box30328_4_gram196_checked : box30328_4_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram195_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram196_run box30328_4_gram196_left_eq box30328_4_gram196_right_eq box30328_4_gram197_checked box30328_4_gram204_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
