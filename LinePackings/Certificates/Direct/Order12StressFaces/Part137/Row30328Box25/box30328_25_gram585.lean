module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_25_gram585_run : box30328_25_gram565_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram565_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram565_right

private def box30328_25_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram565_right 0 0 0 7 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram585_left : Option (Grid 12) := box30328_25_gram585_leftRows.map Grid.ofRows
private theorem box30328_25_gram585_left_eq : splitChild? row30328Orientation.signs box30328_25_gram565_right 0 0 0 7 (140544712837054) false = box30328_25_gram585_left := by decide +kernel

private def box30328_25_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram565_right 0 0 0 7 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram585_right : Option (Grid 12) := box30328_25_gram585_rightRows.map Grid.ofRows
private theorem box30328_25_gram585_right_eq : splitChild? row30328Orientation.signs box30328_25_gram565_right 0 0 0 7 (140544712837054) true = box30328_25_gram585_right := by decide +kernel

private def box30328_25_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram585_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_25_gram586_run0 : Option (Grid 12) := box30328_25_gram586_run0Rows.map Grid.ofRows
private theorem box30328_25_gram586_run0_eq : (box30328_25_gram585_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_25_gram586_run0 := by decide +kernel

private theorem box30328_25_gram586_run : box30328_25_gram585_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_25_gram586_run0 :=
  box30328_25_gram586_run0_eq

private def box30328_25_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram586_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram586_left : Option (Grid 12) := box30328_25_gram586_leftRows.map Grid.ofRows
private theorem box30328_25_gram586_left_eq : splitChild? row30328Orientation.signs box30328_25_gram586_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram586_left := by decide +kernel

private def box30328_25_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram586_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram586_right : Option (Grid 12) := box30328_25_gram586_rightRows.map Grid.ofRows
private theorem box30328_25_gram586_right_eq : splitChild? row30328Orientation.signs box30328_25_gram586_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram586_right := by decide +kernel

private def box30328_25_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram586_left.bind (run row30328Orientation.signs 15 0xb2a0a0b5b052b2a0a0b5b052b2a0a0b5b052b2a0a0b5b2a5b0a5ba75b075))).map Grid.toRows)
private def box30328_25_gram587_run0 : Option (Grid 12) := box30328_25_gram587_run0Rows.map Grid.ofRows
private theorem box30328_25_gram587_run0_eq : (box30328_25_gram586_left.bind (run row30328Orientation.signs 15 0xb2a0a0b5b052b2a0a0b5b052b2a0a0b5b052b2a0a0b5b2a5b0a5ba75b075)) = box30328_25_gram587_run0 := by decide +kernel

private theorem box30328_25_gram587_run : box30328_25_gram586_left.bind (run row30328Orientation.signs 15 0xb2a0a0b5b052b2a0a0b5b052b2a0a0b5b052b2a0a0b5b2a5b0a5ba75b075) = box30328_25_gram587_run0 :=
  box30328_25_gram587_run0_eq

private def box30328_25_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram587_run0 0 0 0 5 (151885685685651) false).map Grid.toRows)
private def box30328_25_gram587_left : Option (Grid 12) := box30328_25_gram587_leftRows.map Grid.ofRows
private theorem box30328_25_gram587_left_eq : splitChild? row30328Orientation.signs box30328_25_gram587_run0 0 0 0 5 (151885685685651) false = box30328_25_gram587_left := by decide +kernel

private def box30328_25_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram587_run0 0 0 0 5 (151885685685651) true).map Grid.toRows)
private def box30328_25_gram587_right : Option (Grid 12) := box30328_25_gram587_rightRows.map Grid.ofRows
private theorem box30328_25_gram587_right_eq : splitChild? row30328Orientation.signs box30328_25_gram587_run0 0 0 0 5 (151885685685651) true = box30328_25_gram587_right := by decide +kernel

private def box30328_25_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram587_left.bind (run row30328Orientation.signs 17 0x32a0a37232a0a372605232a071a56572a372a1b072a032a03120a0b5a372b0522150))).map Grid.toRows)
private def box30328_25_gram588_run0 : Option (Grid 12) := box30328_25_gram588_run0Rows.map Grid.ofRows
private theorem box30328_25_gram588_run0_eq : (box30328_25_gram587_left.bind (run row30328Orientation.signs 17 0x32a0a37232a0a372605232a071a56572a372a1b072a032a03120a0b5a372b0522150)) = box30328_25_gram588_run0 := by decide +kernel

private theorem box30328_25_gram588_run : box30328_25_gram587_left.bind (run row30328Orientation.signs 17 0x32a0a37232a0a372605232a071a56572a372a1b072a032a03120a0b5a372b0522150) = box30328_25_gram588_run0 :=
  box30328_25_gram588_run0_eq

private def box30328_25_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram588_run0 0 0 0 7 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram588_left : Option (Grid 12) := box30328_25_gram588_leftRows.map Grid.ofRows
private theorem box30328_25_gram588_left_eq : splitChild? row30328Orientation.signs box30328_25_gram588_run0 0 0 0 7 (129203739988456) false = box30328_25_gram588_left := by decide +kernel

private def box30328_25_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram588_run0 0 0 0 7 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram588_right : Option (Grid 12) := box30328_25_gram588_rightRows.map Grid.ofRows
private theorem box30328_25_gram588_right_eq : splitChild? row30328Orientation.signs box30328_25_gram588_run0 0 0 0 7 (129203739988456) true = box30328_25_gram588_right := by decide +kernel

private def box30328_25_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram588_left.bind (run row30328Orientation.signs 32 0x763063b860738653605263b86583865286a063b8a8b782b68073a8538753825386a0823053103210a8b78073a8538753b2a063703170531053b731726052b3a032a07130a6726572a372317272a0))).map Grid.toRows)
private def box30328_25_gram589_run0 : Option (Grid 12) := box30328_25_gram589_run0Rows.map Grid.ofRows
private theorem box30328_25_gram589_run0_eq : (box30328_25_gram588_left.bind (run row30328Orientation.signs 32 0x763063b860738653605263b86583865286a063b8a8b782b68073a8538753825386a0823053103210a8b78073a8538753b2a063703170531053b731726052b3a032a07130a6726572a372317272a0)) = box30328_25_gram589_run0 := by decide +kernel

private def box30328_25_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram589_run0.bind (run row30328Orientation.signs 7 0x763063b860738653605263b86583))).map Grid.toRows)
private def box30328_25_gram589_run32 : Option (Grid 12) := box30328_25_gram589_run32Rows.map Grid.ofRows
private theorem box30328_25_gram589_run32_eq : (box30328_25_gram589_run0.bind (run row30328Orientation.signs 7 0x763063b860738653605263b86583)) = box30328_25_gram589_run32 := by decide +kernel

private theorem box30328_25_gram589_run : box30328_25_gram588_left.bind (run row30328Orientation.signs 39 0x763063b860738653605263b86583865286a063b8a8b782b68073a8538753825386a0823053103210a8b78073a8538753b2a063703170531053b731726052b3a032a07130a6726572a372317272a0) = box30328_25_gram589_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x763063b860738653605263b86583865286a063b8a8b782b68073a8538753825386a0823053103210a8b78073a8538753b2a063703170531053b731726052b3a032a07130a6726572a372317272a0 box30328_25_gram589_run0_eq (box30328_25_gram589_run32_eq)

def box30328_25_gram589 : Tree 12 := .close 39 0x763063b860738653605263b86583865286a063b8a8b782b68073a8538753825386a0823053103210a8b78073a8538753b2a063703170531053b731726052b3a032a07130a6726572a372317272a0
private theorem box30328_25_gram589_checked : box30328_25_gram589.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram588_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram589_run (by decide +kernel)

private def box30328_25_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram588_right.bind (run row30328Orientation.signs 32 0x876287b086a076a0a680a8608760a85086508250a830873060b882b680b6a0b582738073a372b052605287b086a0b2a0a8b7b2a7b0a5a0738073a8538753a67265725370327072507230))).map Grid.toRows)
private def box30328_25_gram590_run0 : Option (Grid 12) := box30328_25_gram590_run0Rows.map Grid.ofRows
private theorem box30328_25_gram590_run0_eq : (box30328_25_gram588_right.bind (run row30328Orientation.signs 32 0x876287b086a076a0a680a8608760a85086508250a830873060b882b680b6a0b582738073a372b052605287b086a0b2a0a8b7b2a7b0a5a0738073a8538753a67265725370327072507230)) = box30328_25_gram590_run0 := by decide +kernel

private def box30328_25_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram590_run0.bind (run row30328Orientation.signs 5 0x876287b086a076a0a680))).map Grid.toRows)
private def box30328_25_gram590_run32 : Option (Grid 12) := box30328_25_gram590_run32Rows.map Grid.ofRows
private theorem box30328_25_gram590_run32_eq : (box30328_25_gram590_run0.bind (run row30328Orientation.signs 5 0x876287b086a076a0a680)) = box30328_25_gram590_run32 := by decide +kernel

private theorem box30328_25_gram590_run : box30328_25_gram588_right.bind (run row30328Orientation.signs 37 0x876287b086a076a0a680a8608760a85086508250a830873060b882b680b6a0b582738073a372b052605287b086a0b2a0a8b7b2a7b0a5a0738073a8538753a67265725370327072507230) = box30328_25_gram590_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x876287b086a076a0a680a8608760a85086508250a830873060b882b680b6a0b582738073a372b052605287b086a0b2a0a8b7b2a7b0a5a0738073a8538753a67265725370327072507230 box30328_25_gram590_run0_eq (box30328_25_gram590_run32_eq)

def box30328_25_gram590 : Tree 12 := .close 37 0x876287b086a076a0a680a8608760a85086508250a830873060b882b680b6a0b582738073a372b052605287b086a0b2a0a8b7b2a7b0a5a0738073a8538753a67265725370327072507230
private theorem box30328_25_gram590_checked : box30328_25_gram590.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram588_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram590_run (by decide +kernel)

def box30328_25_gram588 : Tree 12 := .split 17 0x32a0a37232a0a372605232a071a56572a372a1b072a032a03120a0b5a372b0522150 0 7 (129203739988456) box30328_25_gram589 box30328_25_gram590
private theorem box30328_25_gram588_checked : box30328_25_gram588.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram587_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram588_run box30328_25_gram588_left_eq box30328_25_gram588_right_eq box30328_25_gram589_checked box30328_25_gram590_checked

private def box30328_25_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram587_right.bind (run row30328Orientation.signs 30 0x80b6b0868073607387b086b08670873063b880b6807387b086a0b3a0a8b78073a853a372b052605287b0b2a032a0a0b5b0a5a6726572a37253707250))).map Grid.toRows)
private def box30328_25_gram591_run0 : Option (Grid 12) := box30328_25_gram591_run0Rows.map Grid.ofRows
private theorem box30328_25_gram591_run0_eq : (box30328_25_gram587_right.bind (run row30328Orientation.signs 30 0x80b6b0868073607387b086b08670873063b880b6807387b086a0b3a0a8b78073a853a372b052605287b0b2a032a0a0b5b0a5a6726572a37253707250)) = box30328_25_gram591_run0 := by decide +kernel

private theorem box30328_25_gram591_run : box30328_25_gram587_right.bind (run row30328Orientation.signs 30 0x80b6b0868073607387b086b08670873063b880b6807387b086a0b3a0a8b78073a853a372b052605287b0b2a032a0a0b5b0a5a6726572a37253707250) = box30328_25_gram591_run0 :=
  box30328_25_gram591_run0_eq

def box30328_25_gram591 : Tree 12 := .close 30 0x80b6b0868073607387b086b08670873063b880b6807387b086a0b3a0a8b78073a853a372b052605287b0b2a032a0a0b5b0a5a6726572a37253707250
private theorem box30328_25_gram591_checked : box30328_25_gram591.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram587_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram591_run (by decide +kernel)

def box30328_25_gram587 : Tree 12 := .split 15 0xb2a0a0b5b052b2a0a0b5b052b2a0a0b5b052b2a0a0b5b2a5b0a5ba75b075 0 5 (151885685685651) box30328_25_gram588 box30328_25_gram591
private theorem box30328_25_gram587_checked : box30328_25_gram587.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram586_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram587_run box30328_25_gram587_left_eq box30328_25_gram587_right_eq box30328_25_gram588_checked box30328_25_gram591_checked

private def box30328_25_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram586_right.bind (run row30328Orientation.signs 4 0xa8b7b3a787b5ba75))).map Grid.toRows)
private def box30328_25_gram592_run0 : Option (Grid 12) := box30328_25_gram592_run0Rows.map Grid.ofRows
private theorem box30328_25_gram592_run0_eq : (box30328_25_gram586_right.bind (run row30328Orientation.signs 4 0xa8b7b3a787b5ba75)) = box30328_25_gram592_run0 := by decide +kernel

private theorem box30328_25_gram592_run : box30328_25_gram586_right.bind (run row30328Orientation.signs 4 0xa8b7b3a787b5ba75) = box30328_25_gram592_run0 :=
  box30328_25_gram592_run0_eq

private def box30328_25_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram592_run0 0 0 0 5 (151885685685651) false).map Grid.toRows)
private def box30328_25_gram592_left : Option (Grid 12) := box30328_25_gram592_leftRows.map Grid.ofRows
private theorem box30328_25_gram592_left_eq : splitChild? row30328Orientation.signs box30328_25_gram592_run0 0 0 0 5 (151885685685651) false = box30328_25_gram592_left := by decide +kernel

private def box30328_25_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram592_run0 0 0 0 5 (151885685685651) true).map Grid.toRows)
private def box30328_25_gram592_right : Option (Grid 12) := box30328_25_gram592_rightRows.map Grid.ofRows
private theorem box30328_25_gram592_right_eq : splitChild? row30328Orientation.signs box30328_25_gram592_run0 0 0 0 5 (151885685685651) true = box30328_25_gram592_right := by decide +kernel

private def box30328_25_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram592_left.bind (run row30328Orientation.signs 7 0xa0b5b05272a0b2a6a0b5b0522150))).map Grid.toRows)
private def box30328_25_gram593_run0 : Option (Grid 12) := box30328_25_gram593_run0Rows.map Grid.ofRows
private theorem box30328_25_gram593_run0_eq : (box30328_25_gram592_left.bind (run row30328Orientation.signs 7 0xa0b5b05272a0b2a6a0b5b0522150)) = box30328_25_gram593_run0 := by decide +kernel

private theorem box30328_25_gram593_run : box30328_25_gram592_left.bind (run row30328Orientation.signs 7 0xa0b5b05272a0b2a6a0b5b0522150) = box30328_25_gram593_run0 :=
  box30328_25_gram593_run0_eq

private def box30328_25_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram593_run0 0 0 0 7 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram593_left : Option (Grid 12) := box30328_25_gram593_leftRows.map Grid.ofRows
private theorem box30328_25_gram593_left_eq : splitChild? row30328Orientation.signs box30328_25_gram593_run0 0 0 0 7 (129203739988456) false = box30328_25_gram593_left := by decide +kernel

private def box30328_25_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram593_run0 0 0 0 7 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram593_right : Option (Grid 12) := box30328_25_gram593_rightRows.map Grid.ofRows
private theorem box30328_25_gram593_right_eq : splitChild? row30328Orientation.signs box30328_25_gram593_run0 0 0 0 7 (129203739988456) true = box30328_25_gram593_right := by decide +kernel

private def box30328_25_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram593_left.bind (run row30328Orientation.signs 32 0x763063b886536052b37063b865838673b07387536372b3105310321063b853a78675b0736572a372b052b3a072a032a03170a2b5b1a5b275a372a1723172b052b27172a032a0b1a571a5a372a172a07272a071a5b0a5a172a07272a0327071203120))).map Grid.toRows)
private def box30328_25_gram594_run0 : Option (Grid 12) := box30328_25_gram594_run0Rows.map Grid.ofRows
private theorem box30328_25_gram594_run0_eq : (box30328_25_gram593_left.bind (run row30328Orientation.signs 32 0x763063b886536052b37063b865838673b07387536372b3105310321063b853a78675b0736572a372b052b3a072a032a03170a2b5b1a5b275a372a1723172b052b27172a032a0b1a571a5a372a172a07272a071a5b0a5a172a07272a0327071203120)) = box30328_25_gram594_run0 := by decide +kernel

private def box30328_25_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram594_run0.bind (run row30328Orientation.signs 17 0x763063b886536052b37063b865838673b07387536372b3105310321063b853a78675))).map Grid.toRows)
private def box30328_25_gram594_run32 : Option (Grid 12) := box30328_25_gram594_run32Rows.map Grid.ofRows
private theorem box30328_25_gram594_run32_eq : (box30328_25_gram594_run0.bind (run row30328Orientation.signs 17 0x763063b886536052b37063b865838673b07387536372b3105310321063b853a78675)) = box30328_25_gram594_run32 := by decide +kernel

private theorem box30328_25_gram594_run : box30328_25_gram593_left.bind (run row30328Orientation.signs 49 0x763063b886536052b37063b865838673b07387536372b3105310321063b853a78675b0736572a372b052b3a072a032a03170a2b5b1a5b275a372a1723172b052b27172a032a0b1a571a5a372a172a07272a071a5b0a5a172a07272a0327071203120) = box30328_25_gram594_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x763063b886536052b37063b865838673b07387536372b3105310321063b853a78675b0736572a372b052b3a072a032a03170a2b5b1a5b275a372a1723172b052b27172a032a0b1a571a5a372a172a07272a071a5b0a5a172a07272a0327071203120 box30328_25_gram594_run0_eq (box30328_25_gram594_run32_eq)

def box30328_25_gram594 : Tree 12 := .close 49 0x763063b886536052b37063b865838673b07387536372b3105310321063b853a78675b0736572a372b052b3a072a032a03170a2b5b1a5b275a372a1723172b052b27172a032a0b1a571a5a372a172a07272a071a5b0a5a172a07272a0327071203120
private theorem box30328_25_gram594_checked : box30328_25_gram594.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram593_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram594_run (by decide +kernel)

private def box30328_25_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram593_right.bind (run row30328Orientation.signs 32 0x6520658787656073876363728732653265a072a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b052605286a0b3a0b2a072a032a071a5a6726572a372a072b0526052a8b0a1b0b2a072a0b2a7b0a5a0738073657232707230))).map Grid.toRows)
private def box30328_25_gram595_run0 : Option (Grid 12) := box30328_25_gram595_run0Rows.map Grid.ofRows
private theorem box30328_25_gram595_run0_eq : (box30328_25_gram593_right.bind (run row30328Orientation.signs 32 0x6520658787656073876363728732653265a072a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b052605286a0b3a0b2a072a032a071a5a6726572a372a072b0526052a8b0a1b0b2a072a0b2a7b0a5a0738073657232707230)) = box30328_25_gram595_run0 := by decide +kernel

private def box30328_25_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram595_run0.bind (run row30328Orientation.signs 17 0x6520658787656073876363728732653265a072a032a087308230531063b853b782b6))).map Grid.toRows)
private def box30328_25_gram595_run32 : Option (Grid 12) := box30328_25_gram595_run32Rows.map Grid.ofRows
private theorem box30328_25_gram595_run32_eq : (box30328_25_gram595_run0.bind (run row30328Orientation.signs 17 0x6520658787656073876363728732653265a072a032a087308230531063b853b782b6)) = box30328_25_gram595_run32 := by decide +kernel

private theorem box30328_25_gram595_run : box30328_25_gram593_right.bind (run row30328Orientation.signs 49 0x6520658787656073876363728732653265a072a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b052605286a0b3a0b2a072a032a071a5a6726572a372a072b0526052a8b0a1b0b2a072a0b2a7b0a5a0738073657232707230) = box30328_25_gram595_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x6520658787656073876363728732653265a072a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b052605286a0b3a0b2a072a032a071a5a6726572a372a072b0526052a8b0a1b0b2a072a0b2a7b0a5a0738073657232707230 box30328_25_gram595_run0_eq (box30328_25_gram595_run32_eq)

def box30328_25_gram595 : Tree 12 := .close 49 0x6520658787656073876363728732653265a072a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b052605286a0b3a0b2a072a032a071a5a6726572a372a072b0526052a8b0a1b0b2a072a0b2a7b0a5a0738073657232707230
private theorem box30328_25_gram595_checked : box30328_25_gram595.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram593_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram595_run (by decide +kernel)

def box30328_25_gram593 : Tree 12 := .split 7 0xa0b5b05272a0b2a6a0b5b0522150 0 7 (129203739988456) box30328_25_gram594 box30328_25_gram595
private theorem box30328_25_gram593_checked : box30328_25_gram593.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram592_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram593_run box30328_25_gram593_left_eq box30328_25_gram593_right_eq box30328_25_gram594_checked box30328_25_gram595_checked

private def box30328_25_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram592_right.bind (run row30328Orientation.signs 32 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a072a032a05310a3b753b7a2b5a0b571a5a67265723172a1b0b3a032a07130a3b73172b052b3a0b2a072a032a0a3b7a2b5a0b571a5b0a5b052a1b0b3a0b2a0a3b7b3a0a2b5a0b5a372b052b2a072a032a0a2b5b0a5b2a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b05272a0b210a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_25_gram596_run0 : Option (Grid 12) := box30328_25_gram596_run0Rows.map Grid.ofRows
private theorem box30328_25_gram596_run0_eq : (box30328_25_gram592_right.bind (run row30328Orientation.signs 32 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a072a032a05310a3b753b7a2b5a0b571a5a67265723172a1b0b3a032a07130a3b73172b052b3a0b2a072a032a0a3b7a2b5a0b571a5b0a5b052a1b0b3a0b2a0a3b7b3a0a2b5a0b5a372b052b2a072a032a0a2b5b0a5b2a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b05272a0b210a0b5b0a5b0522150)) = box30328_25_gram596_run0 := by decide +kernel

private def box30328_25_gram596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram596_run0.bind (run row30328Orientation.signs 32 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a072a032a05310a3b753b7a2b5a0b571a5a67265723172a1b0b3a032a07130a3b73172b052b3a0b2a072a032a0a3b7a2b5a0b571a5b0a5b052))).map Grid.toRows)
private def box30328_25_gram596_run32 : Option (Grid 12) := box30328_25_gram596_run32Rows.map Grid.ofRows
private theorem box30328_25_gram596_run32_eq : (box30328_25_gram596_run0.bind (run row30328Orientation.signs 32 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a072a032a05310a3b753b7a2b5a0b571a5a67265723172a1b0b3a032a07130a3b73172b052b3a0b2a072a032a0a3b7a2b5a0b571a5b0a5b052)) = box30328_25_gram596_run32 := by decide +kernel

private def box30328_25_gram596_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram596_run32.bind (run row30328Orientation.signs 14 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a8538753))).map Grid.toRows)
private def box30328_25_gram596_run64 : Option (Grid 12) := box30328_25_gram596_run64Rows.map Grid.ofRows
private theorem box30328_25_gram596_run64_eq : (box30328_25_gram596_run32.bind (run row30328Orientation.signs 14 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a8538753)) = box30328_25_gram596_run64 := by decide +kernel

private theorem box30328_25_gram596_run : box30328_25_gram592_right.bind (run row30328Orientation.signs 78 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a072a032a05310a3b753b7a2b5a0b571a5a67265723172a1b0b3a032a07130a3b73172b052b3a0b2a072a032a0a3b7a2b5a0b571a5b0a5b052a1b0b3a0b2a0a3b7b3a0a2b5a0b5a372b052b2a072a032a0a2b5b0a5b2a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b05272a0b210a0b5b0a5b0522150) = box30328_25_gram596_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a072a032a05310a3b753b7a2b5a0b571a5a67265723172a1b0b3a032a07130a3b73172b052b3a0b2a072a032a0a3b7a2b5a0b571a5b0a5b052a1b0b3a0b2a0a3b7b3a0a2b5a0b5a372b052b2a072a032a0a2b5b0a5b2a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b05272a0b210a0b5b0a5b0522150 box30328_25_gram596_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a072a032a05310a3b753b7a2b5a0b571a5a67265723172a1b0b3a032a07130a3b73172b052b3a0b2a072a032a0a3b7a2b5a0b571a5b0a5b052 box30328_25_gram596_run32_eq (box30328_25_gram596_run64_eq))

private def box30328_25_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram596_run64 0 0 0 7 (129203739988456) false).map Grid.toRows)
private def box30328_25_gram596_left : Option (Grid 12) := box30328_25_gram596_leftRows.map Grid.ofRows
private theorem box30328_25_gram596_left_eq : splitChild? row30328Orientation.signs box30328_25_gram596_run64 0 0 0 7 (129203739988456) false = box30328_25_gram596_left := by decide +kernel

private def box30328_25_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram596_run64 0 0 0 7 (129203739988456) true).map Grid.toRows)
private def box30328_25_gram596_right : Option (Grid 12) := box30328_25_gram596_rightRows.map Grid.ofRows
private theorem box30328_25_gram596_right_eq : splitChild? row30328Orientation.signs box30328_25_gram596_run64 0 0 0 7 (129203739988456) true = box30328_25_gram596_right := by decide +kernel

private def box30328_25_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram596_left.bind (run row30328Orientation.signs 32 0x7653538232a0652063b882b6a2b5b275607386536532b3a032a063b853a7867387538253a372637272a032a063b853a782a386738753a3726372a072b0526052b3a072a032a0531063b853a7a2b58675b2756572a372317272a032a082307130))).map Grid.toRows)
private def box30328_25_gram597_run0 : Option (Grid 12) := box30328_25_gram597_run0Rows.map Grid.ofRows
private theorem box30328_25_gram597_run0_eq : (box30328_25_gram596_left.bind (run row30328Orientation.signs 32 0x7653538232a0652063b882b6a2b5b275607386536532b3a032a063b853a7867387538253a372637272a032a063b853a782a386738753a3726372a072b0526052b3a072a032a0531063b853a7a2b58675b2756572a372317272a032a082307130)) = box30328_25_gram597_run0 := by decide +kernel

private def box30328_25_gram597_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram597_run0.bind (run row30328Orientation.signs 16 0x7653538232a0652063b882b6a2b5b275607386536532b3a032a063b853a78673))).map Grid.toRows)
private def box30328_25_gram597_run32 : Option (Grid 12) := box30328_25_gram597_run32Rows.map Grid.ofRows
private theorem box30328_25_gram597_run32_eq : (box30328_25_gram597_run0.bind (run row30328Orientation.signs 16 0x7653538232a0652063b882b6a2b5b275607386536532b3a032a063b853a78673)) = box30328_25_gram597_run32 := by decide +kernel

private theorem box30328_25_gram597_run : box30328_25_gram596_left.bind (run row30328Orientation.signs 48 0x7653538232a0652063b882b6a2b5b275607386536532b3a032a063b853a7867387538253a372637272a032a063b853a782a386738753a3726372a072b0526052b3a072a032a0531063b853a7a2b58675b2756572a372317272a032a082307130) = box30328_25_gram597_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x7653538232a0652063b882b6a2b5b275607386536532b3a032a063b853a7867387538253a372637272a032a063b853a782a386738753a3726372a072b0526052b3a072a032a0531063b853a7a2b58675b2756572a372317272a032a082307130 box30328_25_gram597_run0_eq (box30328_25_gram597_run32_eq)

def box30328_25_gram597 : Tree 12 := .close 48 0x7653538232a0652063b882b6a2b5b275607386536532b3a032a063b853a7867387538253a372637272a032a063b853a782a386738753a3726372a072b0526052b3a072a032a0531063b853a7a2b58675b2756572a372317272a032a082307130
private theorem box30328_25_gram597_checked : box30328_25_gram597.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram596_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram597_run (by decide +kernel)

private def box30328_25_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram596_right.bind (run row30328Orientation.signs 30 0x763063b860b880b686a386738073a853a672a37263726052a8b087b0b3a072a032a063b8a0b5b0a58673a07380736572a372637287b0b3a032a07230))).map Grid.toRows)
private def box30328_25_gram598_run0 : Option (Grid 12) := box30328_25_gram598_run0Rows.map Grid.ofRows
private theorem box30328_25_gram598_run0_eq : (box30328_25_gram596_right.bind (run row30328Orientation.signs 30 0x763063b860b880b686a386738073a853a672a37263726052a8b087b0b3a072a032a063b8a0b5b0a58673a07380736572a372637287b0b3a032a07230)) = box30328_25_gram598_run0 := by decide +kernel

private theorem box30328_25_gram598_run : box30328_25_gram596_right.bind (run row30328Orientation.signs 30 0x763063b860b880b686a386738073a853a672a37263726052a8b087b0b3a072a032a063b8a0b5b0a58673a07380736572a372637287b0b3a032a07230) = box30328_25_gram598_run0 :=
  box30328_25_gram598_run0_eq

def box30328_25_gram598 : Tree 12 := .close 30 0x763063b860b880b686a386738073a853a672a37263726052a8b087b0b3a072a032a063b8a0b5b0a58673a07380736572a372637287b0b3a032a07230
private theorem box30328_25_gram598_checked : box30328_25_gram598.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram596_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram598_run (by decide +kernel)

def box30328_25_gram596 : Tree 12 := .split 78 0x63b8a3b78073875386a0b3a05310a8b7a3b753b7a2b58073a853875331726052b3a0b2a072a032a05310a3b753b7a2b5a0b571a5a67265723172a1b0b3a032a07130a3b73172b052b3a0b2a072a032a0a3b7a2b5a0b571a5b0a5b052a1b0b3a0b2a0a3b7b3a0a2b5a0b5a372b052b2a072a032a0a2b5b0a5b2a0a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b05272a0b210a0b5b0a5b0522150 0 7 (129203739988456) box30328_25_gram597 box30328_25_gram598
private theorem box30328_25_gram596_checked : box30328_25_gram596.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram592_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram596_run box30328_25_gram596_left_eq box30328_25_gram596_right_eq box30328_25_gram597_checked box30328_25_gram598_checked

def box30328_25_gram592 : Tree 12 := .split 4 0xa8b7b3a787b5ba75 0 5 (151885685685651) box30328_25_gram593 box30328_25_gram596
private theorem box30328_25_gram592_checked : box30328_25_gram592.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram586_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram592_run box30328_25_gram592_left_eq box30328_25_gram592_right_eq box30328_25_gram593_checked box30328_25_gram596_checked

def box30328_25_gram586 : Tree 12 := .split 2 0x63723270 5 7 (-147067109458813) box30328_25_gram587 box30328_25_gram592
private theorem box30328_25_gram586_checked : box30328_25_gram586.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram585_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram586_run box30328_25_gram586_left_eq box30328_25_gram586_right_eq box30328_25_gram587_checked box30328_25_gram592_checked

private def box30328_25_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram585_right.bind (run row30328Orientation.signs 13 0x6052b0766572a07260523270a85072a6a0738073a67265727230))).map Grid.toRows)
private def box30328_25_gram599_run0 : Option (Grid 12) := box30328_25_gram599_run0Rows.map Grid.ofRows
private theorem box30328_25_gram599_run0_eq : (box30328_25_gram585_right.bind (run row30328Orientation.signs 13 0x6052b0766572a07260523270a85072a6a0738073a67265727230)) = box30328_25_gram599_run0 := by decide +kernel

private theorem box30328_25_gram599_run : box30328_25_gram585_right.bind (run row30328Orientation.signs 13 0x6052b0766572a07260523270a85072a6a0738073a67265727230) = box30328_25_gram599_run0 :=
  box30328_25_gram599_run0_eq

private def box30328_25_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram599_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram599_left : Option (Grid 12) := box30328_25_gram599_leftRows.map Grid.ofRows
private theorem box30328_25_gram599_left_eq : splitChild? row30328Orientation.signs box30328_25_gram599_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram599_left := by decide +kernel

private def box30328_25_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram599_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram599_right : Option (Grid 12) := box30328_25_gram599_rightRows.map Grid.ofRows
private theorem box30328_25_gram599_right_eq : splitChild? row30328Orientation.signs box30328_25_gram599_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram599_right := by decide +kernel

private def box30328_25_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram599_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram600_run0 : Option (Grid 12) := box30328_25_gram600_run0Rows.map Grid.ofRows
private theorem box30328_25_gram600_run0_eq : (box30328_25_gram599_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram600_run0 := by decide +kernel

private theorem box30328_25_gram600_run : box30328_25_gram599_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram600_run0 :=
  box30328_25_gram600_run0_eq

def box30328_25_gram600 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram600_checked : box30328_25_gram600.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram599_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram600_run (by decide +kernel)

private def box30328_25_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram599_right.bind (run row30328Orientation.signs 22 0xa680a860a850a83080b6a0b5b0a58073a672a372b05287b086a0b2a072a0a8b7b2a7b0a787b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_25_gram601_run0 : Option (Grid 12) := box30328_25_gram601_run0Rows.map Grid.ofRows
private theorem box30328_25_gram601_run0_eq : (box30328_25_gram599_right.bind (run row30328Orientation.signs 22 0xa680a860a850a83080b6a0b5b0a58073a672a372b05287b086a0b2a072a0a8b7b2a7b0a787b5a0b5b0a5ba75)) = box30328_25_gram601_run0 := by decide +kernel

private theorem box30328_25_gram601_run : box30328_25_gram599_right.bind (run row30328Orientation.signs 22 0xa680a860a850a83080b6a0b5b0a58073a672a372b05287b086a0b2a072a0a8b7b2a7b0a787b5a0b5b0a5ba75) = box30328_25_gram601_run0 :=
  box30328_25_gram601_run0_eq

def box30328_25_gram601 : Tree 12 := .close 22 0xa680a860a850a83080b6a0b5b0a58073a672a372b05287b086a0b2a072a0a8b7b2a7b0a787b5a0b5b0a5ba75
private theorem box30328_25_gram601_checked : box30328_25_gram601.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram599_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram601_run (by decide +kernel)

def box30328_25_gram599 : Tree 12 := .split 13 0x6052b0766572a07260523270a85072a6a0738073a67265727230 5 7 (-147067109458813) box30328_25_gram600 box30328_25_gram601
private theorem box30328_25_gram599_checked : box30328_25_gram599.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram585_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram599_run box30328_25_gram599_left_eq box30328_25_gram599_right_eq box30328_25_gram600_checked box30328_25_gram601_checked

def box30328_25_gram585 : Tree 12 := .split 0 0x0 0 7 (140544712837054) box30328_25_gram586 box30328_25_gram599
theorem box30328_25_gram585_checked : box30328_25_gram585.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram565_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram585_run box30328_25_gram585_left_eq box30328_25_gram585_right_eq box30328_25_gram586_checked box30328_25_gram599_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
