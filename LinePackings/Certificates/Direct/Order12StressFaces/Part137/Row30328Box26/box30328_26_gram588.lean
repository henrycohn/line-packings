module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_26_gram588_run : box30328_26_gram587_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram587_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram587_left

private def box30328_26_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram587_left 0 0 0 5 (140865401964689) false).map Grid.toRows)
private def box30328_26_gram588_left : Option (Grid 12) := box30328_26_gram588_leftRows.map Grid.ofRows
private theorem box30328_26_gram588_left_eq : splitChild? row30328Orientation.signs box30328_26_gram587_left 0 0 0 5 (140865401964689) false = box30328_26_gram588_left := by decide +kernel

private def box30328_26_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram587_left 0 0 0 5 (140865401964689) true).map Grid.toRows)
private def box30328_26_gram588_right : Option (Grid 12) := box30328_26_gram588_rightRows.map Grid.ofRows
private theorem box30328_26_gram588_right_eq : splitChild? row30328Orientation.signs box30328_26_gram587_left 0 0 0 5 (140865401964689) true = box30328_26_gram588_right := by decide +kernel

private theorem box30328_26_gram589_run : box30328_26_gram588_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram588_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram588_left

private def box30328_26_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram588_left 0 0 0 7 (140865401964689) false).map Grid.toRows)
private def box30328_26_gram589_left : Option (Grid 12) := box30328_26_gram589_leftRows.map Grid.ofRows
private theorem box30328_26_gram589_left_eq : splitChild? row30328Orientation.signs box30328_26_gram588_left 0 0 0 7 (140865401964689) false = box30328_26_gram589_left := by decide +kernel

private def box30328_26_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram588_left 0 0 0 7 (140865401964689) true).map Grid.toRows)
private def box30328_26_gram589_right : Option (Grid 12) := box30328_26_gram589_rightRows.map Grid.ofRows
private theorem box30328_26_gram589_right_eq : splitChild? row30328Orientation.signs box30328_26_gram588_left 0 0 0 7 (140865401964689) true = box30328_26_gram589_right := by decide +kernel

private def box30328_26_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram589_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_26_gram590_run0 : Option (Grid 12) := box30328_26_gram590_run0Rows.map Grid.ofRows
private theorem box30328_26_gram590_run0_eq : (box30328_26_gram589_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_26_gram590_run0 := by decide +kernel

private theorem box30328_26_gram590_run : box30328_26_gram589_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_26_gram590_run0 :=
  box30328_26_gram590_run0_eq

private def box30328_26_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram590_run0 0 0 5 7 (-188398786697939) false).map Grid.toRows)
private def box30328_26_gram590_left : Option (Grid 12) := box30328_26_gram590_leftRows.map Grid.ofRows
private theorem box30328_26_gram590_left_eq : splitChild? row30328Orientation.signs box30328_26_gram590_run0 0 0 5 7 (-188398786697939) false = box30328_26_gram590_left := by decide +kernel

private def box30328_26_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram590_run0 0 0 5 7 (-188398786697939) true).map Grid.toRows)
private def box30328_26_gram590_right : Option (Grid 12) := box30328_26_gram590_rightRows.map Grid.ofRows
private theorem box30328_26_gram590_right_eq : splitChild? row30328Orientation.signs box30328_26_gram590_run0 0 0 5 7 (-188398786697939) true = box30328_26_gram590_right := by decide +kernel

private def box30328_26_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram590_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram591_run0 : Option (Grid 12) := box30328_26_gram591_run0Rows.map Grid.ofRows
private theorem box30328_26_gram591_run0_eq : (box30328_26_gram590_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram591_run0 := by decide +kernel

private theorem box30328_26_gram591_run : box30328_26_gram590_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram591_run0 :=
  box30328_26_gram591_run0_eq

def box30328_26_gram591 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram591_checked : box30328_26_gram591.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram590_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram591_run (by decide +kernel)

private def box30328_26_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram590_right.bind (run row30328Orientation.signs 3 0xb2a7b0a5ba75))).map Grid.toRows)
private def box30328_26_gram592_run0 : Option (Grid 12) := box30328_26_gram592_run0Rows.map Grid.ofRows
private theorem box30328_26_gram592_run0_eq : (box30328_26_gram590_right.bind (run row30328Orientation.signs 3 0xb2a7b0a5ba75)) = box30328_26_gram592_run0 := by decide +kernel

private theorem box30328_26_gram592_run : box30328_26_gram590_right.bind (run row30328Orientation.signs 3 0xb2a7b0a5ba75) = box30328_26_gram592_run0 :=
  box30328_26_gram592_run0_eq

private def box30328_26_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram592_run0 0 0 0 5 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram592_left : Option (Grid 12) := box30328_26_gram592_leftRows.map Grid.ofRows
private theorem box30328_26_gram592_left_eq : splitChild? row30328Orientation.signs box30328_26_gram592_run0 0 0 0 5 (129547090978453) false = box30328_26_gram592_left := by decide +kernel

private def box30328_26_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram592_run0 0 0 0 5 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram592_right : Option (Grid 12) := box30328_26_gram592_rightRows.map Grid.ofRows
private theorem box30328_26_gram592_right_eq : splitChild? row30328Orientation.signs box30328_26_gram592_run0 0 0 0 5 (129547090978453) true = box30328_26_gram592_right := by decide +kernel

private def box30328_26_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram592_left.bind (run row30328Orientation.signs 23 0xa0b5b052b210b073b3a0a0b5b052b210b073b3a0a0b5b052b210b073b3a0a0b5b052b210a372b052327072502150))).map Grid.toRows)
private def box30328_26_gram593_run0 : Option (Grid 12) := box30328_26_gram593_run0Rows.map Grid.ofRows
private theorem box30328_26_gram593_run0_eq : (box30328_26_gram592_left.bind (run row30328Orientation.signs 23 0xa0b5b052b210b073b3a0a0b5b052b210b073b3a0a0b5b052b210b073b3a0a0b5b052b210a372b052327072502150)) = box30328_26_gram593_run0 := by decide +kernel

private theorem box30328_26_gram593_run : box30328_26_gram592_left.bind (run row30328Orientation.signs 23 0xa0b5b052b210b073b3a0a0b5b052b210b073b3a0a0b5b052b210b073b3a0a0b5b052b210a372b052327072502150) = box30328_26_gram593_run0 :=
  box30328_26_gram593_run0_eq

private def box30328_26_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram593_run0 0 0 0 7 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram593_left : Option (Grid 12) := box30328_26_gram593_leftRows.map Grid.ofRows
private theorem box30328_26_gram593_left_eq : splitChild? row30328Orientation.signs box30328_26_gram593_run0 0 0 0 7 (129547090978453) false = box30328_26_gram593_left := by decide +kernel

private def box30328_26_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram593_run0 0 0 0 7 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram593_right : Option (Grid 12) := box30328_26_gram593_rightRows.map Grid.ofRows
private theorem box30328_26_gram593_right_eq : splitChild? row30328Orientation.signs box30328_26_gram593_run0 0 0 0 7 (129547090978453) true = box30328_26_gram593_right := by decide +kernel

private def box30328_26_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram593_left.bind (run row30328Orientation.signs 32 0x87628732863263703270726082507630852063b880b6827680736073876372638653825387b032a0637082508730763082306520532063b880b6807360738653a372605287b032a0531063b880b66572a3723172a07232a0865072b580738753a37265b065a06370b250532053b7b073b0526052b3a032a0b21071a5b0736572a372a172a072b3a03270725071203120))).map Grid.toRows)
private def box30328_26_gram594_run0 : Option (Grid 12) := box30328_26_gram594_run0Rows.map Grid.ofRows
private theorem box30328_26_gram594_run0_eq : (box30328_26_gram593_left.bind (run row30328Orientation.signs 32 0x87628732863263703270726082507630852063b880b6827680736073876372638653825387b032a0637082508730763082306520532063b880b6807360738653a372605287b032a0531063b880b66572a3723172a07232a0865072b580738753a37265b065a06370b250532053b7b073b0526052b3a032a0b21071a5b0736572a372a172a072b3a03270725071203120)) = box30328_26_gram594_run0 := by decide +kernel

private def box30328_26_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram594_run0.bind (run row30328Orientation.signs 32 0x87628732863263703270726082507630852063b880b6827680736073876372638653825387b032a0637082508730763082306520532063b880b6807360738653a372605287b032a0531063b880b66572))).map Grid.toRows)
private def box30328_26_gram594_run32 : Option (Grid 12) := box30328_26_gram594_run32Rows.map Grid.ofRows
private theorem box30328_26_gram594_run32_eq : (box30328_26_gram594_run0.bind (run row30328Orientation.signs 32 0x87628732863263703270726082507630852063b880b6827680736073876372638653825387b032a0637082508730763082306520532063b880b6807360738653a372605287b032a0531063b880b66572)) = box30328_26_gram594_run32 := by decide +kernel

private def box30328_26_gram594_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram594_run32.bind (run row30328Orientation.signs 8 0x87628732863263703270726082507630))).map Grid.toRows)
private def box30328_26_gram594_run64 : Option (Grid 12) := box30328_26_gram594_run64Rows.map Grid.ofRows
private theorem box30328_26_gram594_run64_eq : (box30328_26_gram594_run32.bind (run row30328Orientation.signs 8 0x87628732863263703270726082507630)) = box30328_26_gram594_run64 := by decide +kernel

private theorem box30328_26_gram594_run : box30328_26_gram593_left.bind (run row30328Orientation.signs 72 0x87628732863263703270726082507630852063b880b6827680736073876372638653825387b032a0637082508730763082306520532063b880b6807360738653a372605287b032a0531063b880b66572a3723172a07232a0865072b580738753a37265b065a06370b250532053b7b073b0526052b3a032a0b21071a5b0736572a372a172a072b3a03270725071203120) = box30328_26_gram594_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x87628732863263703270726082507630852063b880b6827680736073876372638653825387b032a0637082508730763082306520532063b880b6807360738653a372605287b032a0531063b880b66572a3723172a07232a0865072b580738753a37265b065a06370b250532053b7b073b0526052b3a032a0b21071a5b0736572a372a172a072b3a03270725071203120 box30328_26_gram594_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x87628732863263703270726082507630852063b880b6827680736073876372638653825387b032a0637082508730763082306520532063b880b6807360738653a372605287b032a0531063b880b66572 box30328_26_gram594_run32_eq (box30328_26_gram594_run64_eq))

def box30328_26_gram594 : Tree 12 := .close 72 0x87628732863263703270726082507630852063b880b6827680736073876372638653825387b032a0637082508730763082306520532063b880b6807360738653a372605287b032a0531063b880b66572a3723172a07232a0865072b580738753a37265b065a06370b250532053b7b073b0526052b3a032a0b21071a5b0736572a372a172a072b3a03270725071203120
private theorem box30328_26_gram594_checked : box30328_26_gram594.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram593_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram594_run (by decide +kernel)

private def box30328_26_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram593_right.bind (run row30328Orientation.signs 32 0x80b66085658380735372b05287b086b065b086a0b250a830321053b780b6b0738073a8538753637253723172b0526052b3a0b2a032a08650712053b7b3a7b2a7a07380736572a372a0726072327072507230))).map Grid.toRows)
private def box30328_26_gram595_run0 : Option (Grid 12) := box30328_26_gram595_run0Rows.map Grid.ofRows
private theorem box30328_26_gram595_run0_eq : (box30328_26_gram593_right.bind (run row30328Orientation.signs 32 0x80b66085658380735372b05287b086b065b086a0b250a830321053b780b6b0738073a8538753637253723172b0526052b3a0b2a032a08650712053b7b3a7b2a7a07380736572a372a0726072327072507230)) = box30328_26_gram595_run0 := by decide +kernel

private def box30328_26_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram595_run0.bind (run row30328Orientation.signs 9 0x80b66085658380735372b05287b086b065b0))).map Grid.toRows)
private def box30328_26_gram595_run32 : Option (Grid 12) := box30328_26_gram595_run32Rows.map Grid.ofRows
private theorem box30328_26_gram595_run32_eq : (box30328_26_gram595_run0.bind (run row30328Orientation.signs 9 0x80b66085658380735372b05287b086b065b0)) = box30328_26_gram595_run32 := by decide +kernel

private theorem box30328_26_gram595_run : box30328_26_gram593_right.bind (run row30328Orientation.signs 41 0x80b66085658380735372b05287b086b065b086a0b250a830321053b780b6b0738073a8538753637253723172b0526052b3a0b2a032a08650712053b7b3a7b2a7a07380736572a372a0726072327072507230) = box30328_26_gram595_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x80b66085658380735372b05287b086b065b086a0b250a830321053b780b6b0738073a8538753637253723172b0526052b3a0b2a032a08650712053b7b3a7b2a7a07380736572a372a0726072327072507230 box30328_26_gram595_run0_eq (box30328_26_gram595_run32_eq)

def box30328_26_gram595 : Tree 12 := .close 41 0x80b66085658380735372b05287b086b065b086a0b250a830321053b780b6b0738073a8538753637253723172b0526052b3a0b2a032a08650712053b7b3a7b2a7a07380736572a372a0726072327072507230
private theorem box30328_26_gram595_checked : box30328_26_gram595.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram593_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram595_run (by decide +kernel)

def box30328_26_gram593 : Tree 12 := .split 23 0xa0b5b052b210b073b3a0a0b5b052b210b073b3a0a0b5b052b210b073b3a0a0b5b052b210a372b052327072502150 0 7 (129547090978453) box30328_26_gram594 box30328_26_gram595
private theorem box30328_26_gram593_checked : box30328_26_gram593.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram592_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram593_run box30328_26_gram593_left_eq box30328_26_gram593_right_eq box30328_26_gram594_checked box30328_26_gram595_checked

private def box30328_26_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram592_right.bind (run row30328Orientation.signs 26 0x86508073875365b065a053b7a0b5b073b052b3a0b2a0a0b5a372b052605232a0b210a0b5b0a56572a372b052b271725071502150))).map Grid.toRows)
private def box30328_26_gram596_run0 : Option (Grid 12) := box30328_26_gram596_run0Rows.map Grid.ofRows
private theorem box30328_26_gram596_run0_eq : (box30328_26_gram592_right.bind (run row30328Orientation.signs 26 0x86508073875365b065a053b7a0b5b073b052b3a0b2a0a0b5a372b052605232a0b210a0b5b0a56572a372b052b271725071502150)) = box30328_26_gram596_run0 := by decide +kernel

private theorem box30328_26_gram596_run : box30328_26_gram592_right.bind (run row30328Orientation.signs 26 0x86508073875365b065a053b7a0b5b073b052b3a0b2a0a0b5a372b052605232a0b210a0b5b0a56572a372b052b271725071502150) = box30328_26_gram596_run0 :=
  box30328_26_gram596_run0_eq

private def box30328_26_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram596_run0 0 0 0 7 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram596_left : Option (Grid 12) := box30328_26_gram596_leftRows.map Grid.ofRows
private theorem box30328_26_gram596_left_eq : splitChild? row30328Orientation.signs box30328_26_gram596_run0 0 0 0 7 (129547090978453) false = box30328_26_gram596_left := by decide +kernel

private def box30328_26_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram596_run0 0 0 0 7 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram596_right : Option (Grid 12) := box30328_26_gram596_rightRows.map Grid.ofRows
private theorem box30328_26_gram596_right_eq : splitChild? row30328Orientation.signs box30328_26_gram596_run0 0 0 0 7 (129547090978453) true = box30328_26_gram596_right := by decide +kernel

private def box30328_26_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram596_left.bind (run row30328Orientation.signs 10 0x7063605263b86583865365b063b8b07363705370))).map Grid.toRows)
private def box30328_26_gram597_run0 : Option (Grid 12) := box30328_26_gram597_run0Rows.map Grid.ofRows
private theorem box30328_26_gram597_run0_eq : (box30328_26_gram596_left.bind (run row30328Orientation.signs 10 0x7063605263b86583865365b063b8b07363705370)) = box30328_26_gram597_run0 := by decide +kernel

private theorem box30328_26_gram597_run : box30328_26_gram596_left.bind (run row30328Orientation.signs 10 0x7063605263b86583865365b063b8b07363705370) = box30328_26_gram597_run0 :=
  box30328_26_gram597_run0_eq

def box30328_26_gram597 : Tree 12 := .close 10 0x7063605263b86583865365b063b8b07363705370
private theorem box30328_26_gram597_checked : box30328_26_gram597.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram596_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram597_run (by decide +kernel)

private def box30328_26_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram596_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram598_run0 : Option (Grid 12) := box30328_26_gram598_run0Rows.map Grid.ofRows
private theorem box30328_26_gram598_run0_eq : (box30328_26_gram596_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram598_run0 := by decide +kernel

private theorem box30328_26_gram598_run : box30328_26_gram596_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram598_run0 :=
  box30328_26_gram598_run0_eq

def box30328_26_gram598 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram598_checked : box30328_26_gram598.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram596_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram598_run (by decide +kernel)

def box30328_26_gram596 : Tree 12 := .split 26 0x86508073875365b065a053b7a0b5b073b052b3a0b2a0a0b5a372b052605232a0b210a0b5b0a56572a372b052b271725071502150 0 7 (129547090978453) box30328_26_gram597 box30328_26_gram598
private theorem box30328_26_gram596_checked : box30328_26_gram596.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram592_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram596_run box30328_26_gram596_left_eq box30328_26_gram596_right_eq box30328_26_gram597_checked box30328_26_gram598_checked

def box30328_26_gram592 : Tree 12 := .split 3 0xb2a7b0a5ba75 0 5 (129547090978453) box30328_26_gram593 box30328_26_gram596
private theorem box30328_26_gram592_checked : box30328_26_gram592.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram590_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram592_run box30328_26_gram592_left_eq box30328_26_gram592_right_eq box30328_26_gram593_checked box30328_26_gram596_checked

def box30328_26_gram590 : Tree 12 := .split 2 0x63723270 5 7 (-188398786697939) box30328_26_gram591 box30328_26_gram592
private theorem box30328_26_gram590_checked : box30328_26_gram590.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram589_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram590_run box30328_26_gram590_left_eq box30328_26_gram590_right_eq box30328_26_gram591_checked box30328_26_gram592_checked

private def box30328_26_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram589_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram599_run0 : Option (Grid 12) := box30328_26_gram599_run0Rows.map Grid.ofRows
private theorem box30328_26_gram599_run0_eq : (box30328_26_gram589_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram599_run0 := by decide +kernel

private theorem box30328_26_gram599_run : box30328_26_gram589_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram599_run0 :=
  box30328_26_gram599_run0_eq

def box30328_26_gram599 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram599_checked : box30328_26_gram599.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram589_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram599_run (by decide +kernel)

def box30328_26_gram589 : Tree 12 := .split 0 0x0 0 7 (140865401964689) box30328_26_gram590 box30328_26_gram599
private theorem box30328_26_gram589_checked : box30328_26_gram589.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram588_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram589_run box30328_26_gram589_left_eq box30328_26_gram589_right_eq box30328_26_gram590_checked box30328_26_gram599_checked

private def box30328_26_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram588_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram600_run0 : Option (Grid 12) := box30328_26_gram600_run0Rows.map Grid.ofRows
private theorem box30328_26_gram600_run0_eq : (box30328_26_gram588_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram600_run0 := by decide +kernel

private theorem box30328_26_gram600_run : box30328_26_gram588_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram600_run0 :=
  box30328_26_gram600_run0_eq

def box30328_26_gram600 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram600_checked : box30328_26_gram600.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram588_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram600_run (by decide +kernel)

def box30328_26_gram588 : Tree 12 := .split 0 0x0 0 5 (140865401964689) box30328_26_gram589 box30328_26_gram600
theorem box30328_26_gram588_checked : box30328_26_gram588.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram587_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram588_run box30328_26_gram588_left_eq box30328_26_gram588_right_eq box30328_26_gram589_checked box30328_26_gram600_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
