module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_20_gram457_run : box30328_20_gram439_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram439_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram439_right

private def box30328_20_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram439_right 0 0 0 7 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram457_left : Option (Grid 12) := box30328_20_gram457_leftRows.map Grid.ofRows
private theorem box30328_20_gram457_left_eq : splitChild? row30328Orientation.signs box30328_20_gram439_right 0 0 0 7 (138943994674910) false = box30328_20_gram457_left := by decide +kernel

private def box30328_20_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram439_right 0 0 0 7 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram457_right : Option (Grid 12) := box30328_20_gram457_rightRows.map Grid.ofRows
private theorem box30328_20_gram457_right_eq : splitChild? row30328Orientation.signs box30328_20_gram439_right 0 0 0 7 (138943994674910) true = box30328_20_gram457_right := by decide +kernel

private def box30328_20_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram457_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_20_gram458_run0 : Option (Grid 12) := box30328_20_gram458_run0Rows.map Grid.ofRows
private theorem box30328_20_gram458_run0_eq : (box30328_20_gram457_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_20_gram458_run0 := by decide +kernel

private theorem box30328_20_gram458_run : box30328_20_gram457_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_20_gram458_run0 :=
  box30328_20_gram458_run0_eq

private def box30328_20_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram458_run0 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram458_left : Option (Grid 12) := box30328_20_gram458_leftRows.map Grid.ofRows
private theorem box30328_20_gram458_left_eq : splitChild? row30328Orientation.signs box30328_20_gram458_run0 0 0 5 7 (-144259190227577) false = box30328_20_gram458_left := by decide +kernel

private def box30328_20_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram458_run0 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram458_right : Option (Grid 12) := box30328_20_gram458_rightRows.map Grid.ofRows
private theorem box30328_20_gram458_right_eq : splitChild? row30328Orientation.signs box30328_20_gram458_run0 0 0 5 7 (-144259190227577) true = box30328_20_gram458_right := by decide +kernel

private def box30328_20_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram458_left.bind (run row30328Orientation.signs 20 0xa37272a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_20_gram459_run0 : Option (Grid 12) := box30328_20_gram459_run0Rows.map Grid.ofRows
private theorem box30328_20_gram459_run0_eq : (box30328_20_gram458_left.bind (run row30328Orientation.signs 20 0xa37272a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0a7a0b5b0a5ba75b075)) = box30328_20_gram459_run0 := by decide +kernel

private theorem box30328_20_gram459_run : box30328_20_gram458_left.bind (run row30328Orientation.signs 20 0xa37272a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0a7a0b5b0a5ba75b075) = box30328_20_gram459_run0 :=
  box30328_20_gram459_run0_eq

private def box30328_20_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram459_run0 0 0 0 5 (150397822255976) false).map Grid.toRows)
private def box30328_20_gram459_left : Option (Grid 12) := box30328_20_gram459_leftRows.map Grid.ofRows
private theorem box30328_20_gram459_left_eq : splitChild? row30328Orientation.signs box30328_20_gram459_run0 0 0 0 5 (150397822255976) false = box30328_20_gram459_left := by decide +kernel

private def box30328_20_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram459_run0 0 0 0 5 (150397822255976) true).map Grid.toRows)
private def box30328_20_gram459_right : Option (Grid 12) := box30328_20_gram459_rightRows.map Grid.ofRows
private theorem box30328_20_gram459_right_eq : splitChild? row30328Orientation.signs box30328_20_gram459_run0 0 0 0 5 (150397822255976) true = box30328_20_gram459_right := by decide +kernel

private def box30328_20_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram459_left.bind (run row30328Orientation.signs 32 0x53b7b3a0a3b7b0733172b3a0a3b7b3a0a3b7b3a032a07130a3b7b0733172b3a0a3b7b3a0a0b571a5a372b052a1b0b2a072a032a03120a0b5a372b052b2a032a02150))).map Grid.toRows)
private def box30328_20_gram460_run0 : Option (Grid 12) := box30328_20_gram460_run0Rows.map Grid.ofRows
private theorem box30328_20_gram460_run0_eq : (box30328_20_gram459_left.bind (run row30328Orientation.signs 32 0x53b7b3a0a3b7b0733172b3a0a3b7b3a0a3b7b3a032a07130a3b7b0733172b3a0a3b7b3a0a0b571a5a372b052a1b0b2a072a032a03120a0b5a372b052b2a032a02150)) = box30328_20_gram460_run0 := by decide +kernel

private def box30328_20_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram460_run0.bind (run row30328Orientation.signs 1 0x53b7))).map Grid.toRows)
private def box30328_20_gram460_run32 : Option (Grid 12) := box30328_20_gram460_run32Rows.map Grid.ofRows
private theorem box30328_20_gram460_run32_eq : (box30328_20_gram460_run0.bind (run row30328Orientation.signs 1 0x53b7)) = box30328_20_gram460_run32 := by decide +kernel

private theorem box30328_20_gram460_run : box30328_20_gram459_left.bind (run row30328Orientation.signs 33 0x53b7b3a0a3b7b0733172b3a0a3b7b3a0a3b7b3a032a07130a3b7b0733172b3a0a3b7b3a0a0b571a5a372b052a1b0b2a072a032a03120a0b5a372b052b2a032a02150) = box30328_20_gram460_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x53b7b3a0a3b7b0733172b3a0a3b7b3a0a3b7b3a032a07130a3b7b0733172b3a0a3b7b3a0a0b571a5a372b052a1b0b2a072a032a03120a0b5a372b052b2a032a02150 box30328_20_gram460_run0_eq (box30328_20_gram460_run32_eq)

private def box30328_20_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram460_run32 0 0 0 7 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram460_left : Option (Grid 12) := box30328_20_gram460_leftRows.map Grid.ofRows
private theorem box30328_20_gram460_left_eq : splitChild? row30328Orientation.signs box30328_20_gram460_run32 0 0 0 7 (127490167093844) false = box30328_20_gram460_left := by decide +kernel

private def box30328_20_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram460_run32 0 0 0 7 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram460_right : Option (Grid 12) := box30328_20_gram460_rightRows.map Grid.ofRows
private theorem box30328_20_gram460_right_eq : splitChild? row30328Orientation.signs box30328_20_gram460_run32 0 0 0 7 (127490167093844) true = box30328_20_gram460_right := by decide +kernel

private def box30328_20_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram460_left.bind (run row30328Orientation.signs 29 0x6073605263b8658386a063b88073a85387536572a3726372a8b086a053103210a8b78073a8538753a672317053b7b0733172607271b072a0b370))).map Grid.toRows)
private def box30328_20_gram461_run0 : Option (Grid 12) := box30328_20_gram461_run0Rows.map Grid.ofRows
private theorem box30328_20_gram461_run0_eq : (box30328_20_gram460_left.bind (run row30328Orientation.signs 29 0x6073605263b8658386a063b88073a85387536572a3726372a8b086a053103210a8b78073a8538753a672317053b7b0733172607271b072a0b370)) = box30328_20_gram461_run0 := by decide +kernel

private theorem box30328_20_gram461_run : box30328_20_gram460_left.bind (run row30328Orientation.signs 29 0x6073605263b8658386a063b88073a85387536572a3726372a8b086a053103210a8b78073a8538753a672317053b7b0733172607271b072a0b370) = box30328_20_gram461_run0 :=
  box30328_20_gram461_run0_eq

def box30328_20_gram461 : Tree 12 := .close 29 0x6073605263b8658386a063b88073a85387536572a3726372a8b086a053103210a8b78073a8538753a672317053b7b0733172607271b072a0b370
private theorem box30328_20_gram461_checked : box30328_20_gram461.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram460_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram461_run (by decide +kernel)

private def box30328_20_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram460_right.bind (run row30328Orientation.signs 32 0x60b880b680736073605287b086a063b880b680736572b0526052a8b087b086a0b2a072a0b3706370a8b7b2a7b0a5a0738073a8538753a6726572a3726072725072305310))).map Grid.toRows)
private def box30328_20_gram462_run0 : Option (Grid 12) := box30328_20_gram462_run0Rows.map Grid.ofRows
private theorem box30328_20_gram462_run0_eq : (box30328_20_gram460_right.bind (run row30328Orientation.signs 32 0x60b880b680736073605287b086a063b880b680736572b0526052a8b087b086a0b2a072a0b3706370a8b7b2a7b0a5a0738073a8538753a6726572a3726072725072305310)) = box30328_20_gram462_run0 := by decide +kernel

private def box30328_20_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram462_run0.bind (run row30328Orientation.signs 2 0x60b880b6))).map Grid.toRows)
private def box30328_20_gram462_run32 : Option (Grid 12) := box30328_20_gram462_run32Rows.map Grid.ofRows
private theorem box30328_20_gram462_run32_eq : (box30328_20_gram462_run0.bind (run row30328Orientation.signs 2 0x60b880b6)) = box30328_20_gram462_run32 := by decide +kernel

private theorem box30328_20_gram462_run : box30328_20_gram460_right.bind (run row30328Orientation.signs 34 0x60b880b680736073605287b086a063b880b680736572b0526052a8b087b086a0b2a072a0b3706370a8b7b2a7b0a5a0738073a8538753a6726572a3726072725072305310) = box30328_20_gram462_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x60b880b680736073605287b086a063b880b680736572b0526052a8b087b086a0b2a072a0b3706370a8b7b2a7b0a5a0738073a8538753a6726572a3726072725072305310 box30328_20_gram462_run0_eq (box30328_20_gram462_run32_eq)

def box30328_20_gram462 : Tree 12 := .close 34 0x60b880b680736073605287b086a063b880b680736572b0526052a8b087b086a0b2a072a0b3706370a8b7b2a7b0a5a0738073a8538753a6726572a3726072725072305310
private theorem box30328_20_gram462_checked : box30328_20_gram462.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram460_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram462_run (by decide +kernel)

def box30328_20_gram460 : Tree 12 := .split 33 0x53b7b3a0a3b7b0733172b3a0a3b7b3a0a3b7b3a032a07130a3b7b0733172b3a0a3b7b3a0a0b571a5a372b052a1b0b2a072a032a03120a0b5a372b052b2a032a02150 0 7 (127490167093844) box30328_20_gram461 box30328_20_gram462
private theorem box30328_20_gram460_checked : box30328_20_gram460.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram459_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram460_run box30328_20_gram460_left_eq box30328_20_gram460_right_eq box30328_20_gram461_checked box30328_20_gram462_checked

private def box30328_20_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram459_right.bind (run row30328Orientation.signs 32 0x80767685867587657083807360738052605287b065b082508730652063b882b68073607386538672805287b086a063708730531063b853b782b680b68073a8538253a67231726052a8b087b086a065a0b3a032a082508230531053b772b58073a853a6726572a3723172b0526052a8b087b065a0b3a0b2a032a05310a8b753b772b5a0b571a580736572a3723172b052605287b0a1b0b3a0b2a072a032a0a0b571a5b0a56572a372b052a1b0b2a032a0725071502150))).map Grid.toRows)
private def box30328_20_gram463_run0 : Option (Grid 12) := box30328_20_gram463_run0Rows.map Grid.ofRows
private theorem box30328_20_gram463_run0_eq : (box30328_20_gram459_right.bind (run row30328Orientation.signs 32 0x80767685867587657083807360738052605287b065b082508730652063b882b68073607386538672805287b086a063708730531063b853b782b680b68073a8538253a67231726052a8b087b086a065a0b3a032a082508230531053b772b58073a853a6726572a3723172b0526052a8b087b065a0b3a0b2a032a05310a8b753b772b5a0b571a580736572a3723172b052605287b0a1b0b3a0b2a072a032a0a0b571a5b0a56572a372b052a1b0b2a032a0725071502150)) = box30328_20_gram463_run0 := by decide +kernel

private def box30328_20_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram463_run0.bind (run row30328Orientation.signs 32 0x80767685867587657083807360738052605287b065b082508730652063b882b68073607386538672805287b086a063708730531063b853b782b680b68073a8538253a67231726052a8b087b086a065a0b3a032a082508230531053b772b58073a853a6726572a3723172b0526052a8b087b065a0b3a0))).map Grid.toRows)
private def box30328_20_gram463_run32 : Option (Grid 12) := box30328_20_gram463_run32Rows.map Grid.ofRows
private theorem box30328_20_gram463_run32_eq : (box30328_20_gram463_run0.bind (run row30328Orientation.signs 32 0x80767685867587657083807360738052605287b065b082508730652063b882b68073607386538672805287b086a063708730531063b853b782b680b68073a8538253a67231726052a8b087b086a065a0b3a032a082508230531053b772b58073a853a6726572a3723172b0526052a8b087b065a0b3a0)) = box30328_20_gram463_run32 := by decide +kernel

private def box30328_20_gram463_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram463_run32.bind (run row30328Orientation.signs 27 0x80767685867587657083807360738052605287b065b082508730652063b882b68073607386538672805287b086a063708730531063b8))).map Grid.toRows)
private def box30328_20_gram463_run64 : Option (Grid 12) := box30328_20_gram463_run64Rows.map Grid.ofRows
private theorem box30328_20_gram463_run64_eq : (box30328_20_gram463_run32.bind (run row30328Orientation.signs 27 0x80767685867587657083807360738052605287b065b082508730652063b882b68073607386538672805287b086a063708730531063b8)) = box30328_20_gram463_run64 := by decide +kernel

private theorem box30328_20_gram463_run : box30328_20_gram459_right.bind (run row30328Orientation.signs 91 0x80767685867587657083807360738052605287b065b082508730652063b882b68073607386538672805287b086a063708730531063b853b782b680b68073a8538253a67231726052a8b087b086a065a0b3a032a082508230531053b772b58073a853a6726572a3723172b0526052a8b087b065a0b3a0b2a032a05310a8b753b772b5a0b571a580736572a3723172b052605287b0a1b0b3a0b2a072a032a0a0b571a5b0a56572a372b052a1b0b2a032a0725071502150) = box30328_20_gram463_run64 :=
  run_from_eq row30328Orientation.signs 32 59 0x80767685867587657083807360738052605287b065b082508730652063b882b68073607386538672805287b086a063708730531063b853b782b680b68073a8538253a67231726052a8b087b086a065a0b3a032a082508230531053b772b58073a853a6726572a3723172b0526052a8b087b065a0b3a0b2a032a05310a8b753b772b5a0b571a580736572a3723172b052605287b0a1b0b3a0b2a072a032a0a0b571a5b0a56572a372b052a1b0b2a032a0725071502150 box30328_20_gram463_run0_eq (run_from_eq row30328Orientation.signs 32 27 0x80767685867587657083807360738052605287b065b082508730652063b882b68073607386538672805287b086a063708730531063b853b782b680b68073a8538253a67231726052a8b087b086a065a0b3a032a082508230531053b772b58073a853a6726572a3723172b0526052a8b087b065a0b3a0 box30328_20_gram463_run32_eq (box30328_20_gram463_run64_eq))

def box30328_20_gram463 : Tree 12 := .close 91 0x80767685867587657083807360738052605287b065b082508730652063b882b68073607386538672805287b086a063708730531063b853b782b680b68073a8538253a67231726052a8b087b086a065a0b3a032a082508230531053b772b58073a853a6726572a3723172b0526052a8b087b065a0b3a0b2a032a05310a8b753b772b5a0b571a580736572a3723172b052605287b0a1b0b3a0b2a072a032a0a0b571a5b0a56572a372b052a1b0b2a032a0725071502150
private theorem box30328_20_gram463_checked : box30328_20_gram463.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram459_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram463_run (by decide +kernel)

def box30328_20_gram459 : Tree 12 := .split 20 0xa37272a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b0a7a0b5b0a5ba75b075 0 5 (150397822255976) box30328_20_gram460 box30328_20_gram463
private theorem box30328_20_gram459_checked : box30328_20_gram459.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram458_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram459_run box30328_20_gram459_left_eq box30328_20_gram459_right_eq box30328_20_gram460_checked box30328_20_gram463_checked

private def box30328_20_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram458_right.bind (run row30328Orientation.signs 7 0xa0b565a7b3a7b0a7b2a687b5ba75))).map Grid.toRows)
private def box30328_20_gram464_run0 : Option (Grid 12) := box30328_20_gram464_run0Rows.map Grid.ofRows
private theorem box30328_20_gram464_run0_eq : (box30328_20_gram458_right.bind (run row30328Orientation.signs 7 0xa0b565a7b3a7b0a7b2a687b5ba75)) = box30328_20_gram464_run0 := by decide +kernel

private theorem box30328_20_gram464_run : box30328_20_gram458_right.bind (run row30328Orientation.signs 7 0xa0b565a7b3a7b0a7b2a687b5ba75) = box30328_20_gram464_run0 :=
  box30328_20_gram464_run0_eq

private def box30328_20_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram464_run0 0 0 0 5 (150397822255976) false).map Grid.toRows)
private def box30328_20_gram464_left : Option (Grid 12) := box30328_20_gram464_leftRows.map Grid.ofRows
private theorem box30328_20_gram464_left_eq : splitChild? row30328Orientation.signs box30328_20_gram464_run0 0 0 0 5 (150397822255976) false = box30328_20_gram464_left := by decide +kernel

private def box30328_20_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram464_run0 0 0 0 5 (150397822255976) true).map Grid.toRows)
private def box30328_20_gram464_right : Option (Grid 12) := box30328_20_gram464_rightRows.map Grid.ofRows
private theorem box30328_20_gram464_right_eq : splitChild? row30328Orientation.signs box30328_20_gram464_run0 0 0 0 5 (150397822255976) true = box30328_20_gram464_right := by decide +kernel

private def box30328_20_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram464_left.bind (run row30328Orientation.signs 17 0x71a5a1b0a0b5b052b2a6b0a5a67272a0a0b5b052b2a6a67272a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_20_gram465_run0 : Option (Grid 12) := box30328_20_gram465_run0Rows.map Grid.ofRows
private theorem box30328_20_gram465_run0_eq : (box30328_20_gram464_left.bind (run row30328Orientation.signs 17 0x71a5a1b0a0b5b052b2a6b0a5a67272a0a0b5b052b2a6a67272a0a0b5b0a5b0522150)) = box30328_20_gram465_run0 := by decide +kernel

private theorem box30328_20_gram465_run : box30328_20_gram464_left.bind (run row30328Orientation.signs 17 0x71a5a1b0a0b5b052b2a6b0a5a67272a0a0b5b052b2a6a67272a0a0b5b0a5b0522150) = box30328_20_gram465_run0 :=
  box30328_20_gram465_run0_eq

private def box30328_20_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram465_run0 0 0 0 7 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram465_left : Option (Grid 12) := box30328_20_gram465_leftRows.map Grid.ofRows
private theorem box30328_20_gram465_left_eq : splitChild? row30328Orientation.signs box30328_20_gram465_run0 0 0 0 7 (127490167093844) false = box30328_20_gram465_left := by decide +kernel

private def box30328_20_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram465_run0 0 0 0 7 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram465_right : Option (Grid 12) := box30328_20_gram465_rightRows.map Grid.ofRows
private theorem box30328_20_gram465_right_eq : splitChild? row30328Orientation.signs box30328_20_gram465_run0 0 0 0 7 (127490167093844) true = box30328_20_gram465_right := by decide +kernel

private def box30328_20_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram465_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583726386536372653272a05310321063b853b7a2b5b3a58675b2756572a372a07272a032a031705310a0b7a2b571a5b275a372a1723172b052b27172a032a0b1a571a5a372a172a07272a0327071203120))).map Grid.toRows)
private def box30328_20_gram466_run0 : Option (Grid 12) := box30328_20_gram466_run0Rows.map Grid.ofRows
private theorem box30328_20_gram466_run0_eq : (box30328_20_gram465_left.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583726386536372653272a05310321063b853b7a2b5b3a58675b2756572a372a07272a032a031705310a0b7a2b571a5b275a372a1723172b052b27172a032a0b1a571a5a372a172a07272a0327071203120)) = box30328_20_gram466_run0 := by decide +kernel

private def box30328_20_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram466_run0.bind (run row30328Orientation.signs 14 0x327676b572b56385b2656583726386536372653272a05310321063b8))).map Grid.toRows)
private def box30328_20_gram466_run32 : Option (Grid 12) := box30328_20_gram466_run32Rows.map Grid.ofRows
private theorem box30328_20_gram466_run32_eq : (box30328_20_gram466_run0.bind (run row30328Orientation.signs 14 0x327676b572b56385b2656583726386536372653272a05310321063b8)) = box30328_20_gram466_run32 := by decide +kernel

private theorem box30328_20_gram466_run : box30328_20_gram465_left.bind (run row30328Orientation.signs 46 0x327676b572b56385b2656583726386536372653272a05310321063b853b7a2b5b3a58675b2756572a372a07272a032a031705310a0b7a2b571a5b275a372a1723172b052b27172a032a0b1a571a5a372a172a07272a0327071203120) = box30328_20_gram466_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x327676b572b56385b2656583726386536372653272a05310321063b853b7a2b5b3a58675b2756572a372a07272a032a031705310a0b7a2b571a5b275a372a1723172b052b27172a032a0b1a571a5a372a172a07272a0327071203120 box30328_20_gram466_run0_eq (box30328_20_gram466_run32_eq)

def box30328_20_gram466 : Tree 12 := .close 46 0x327676b572b56385b2656583726386536372653272a05310321063b853b7a2b5b3a58675b2756572a372a07272a032a031705310a0b7a2b571a5b275a372a1723172b052b27172a032a0b1a571a5a372a172a07272a0327071203120
private theorem box30328_20_gram466_checked : box30328_20_gram466.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram465_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram466_run (by decide +kernel)

private def box30328_20_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram465_right.bind (run row30328Orientation.signs 32 0x8563865363727632653272a032a0531063b853b7a2b5b275a3723172a072b3a072a032a0865071a56572a372a172a0726072b05272a032a0a1207120b210b0a7a0738073a372a072327072303120))).map Grid.toRows)
private def box30328_20_gram467_run0 : Option (Grid 12) := box30328_20_gram467_run0Rows.map Grid.ofRows
private theorem box30328_20_gram467_run0_eq : (box30328_20_gram465_right.bind (run row30328Orientation.signs 32 0x8563865363727632653272a032a0531063b853b7a2b5b275a3723172a072b3a072a032a0865071a56572a372a172a0726072b05272a032a0a1207120b210b0a7a0738073a372a072327072303120)) = box30328_20_gram467_run0 := by decide +kernel

private def box30328_20_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram467_run0.bind (run row30328Orientation.signs 7 0x8563865363727632653272a032a0))).map Grid.toRows)
private def box30328_20_gram467_run32 : Option (Grid 12) := box30328_20_gram467_run32Rows.map Grid.ofRows
private theorem box30328_20_gram467_run32_eq : (box30328_20_gram467_run0.bind (run row30328Orientation.signs 7 0x8563865363727632653272a032a0)) = box30328_20_gram467_run32 := by decide +kernel

private theorem box30328_20_gram467_run : box30328_20_gram465_right.bind (run row30328Orientation.signs 39 0x8563865363727632653272a032a0531063b853b7a2b5b275a3723172a072b3a072a032a0865071a56572a372a172a0726072b05272a032a0a1207120b210b0a7a0738073a372a072327072303120) = box30328_20_gram467_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x8563865363727632653272a032a0531063b853b7a2b5b275a3723172a072b3a072a032a0865071a56572a372a172a0726072b05272a032a0a1207120b210b0a7a0738073a372a072327072303120 box30328_20_gram467_run0_eq (box30328_20_gram467_run32_eq)

def box30328_20_gram467 : Tree 12 := .close 39 0x8563865363727632653272a032a0531063b853b7a2b5b275a3723172a072b3a072a032a0865071a56572a372a172a0726072b05272a032a0a1207120b210b0a7a0738073a372a072327072303120
private theorem box30328_20_gram467_checked : box30328_20_gram467.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram465_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram467_run (by decide +kernel)

def box30328_20_gram465 : Tree 12 := .split 17 0x71a5a1b0a0b5b052b2a6b0a5a67272a0a0b5b052b2a6a67272a0a0b5b0a5b0522150 0 7 (127490167093844) box30328_20_gram466 box30328_20_gram467
private theorem box30328_20_gram465_checked : box30328_20_gram465.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram464_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram465_run box30328_20_gram465_left_eq box30328_20_gram465_right_eq box30328_20_gram466_checked box30328_20_gram467_checked

private def box30328_20_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram464_right.bind (run row30328Orientation.signs 32 0x63b8a8b7a3b753b7a2b5a0b571a58675b07365723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b1a5b073b052a1b0b3a0b2a032a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b0a5b052b3a0b2a0a2b5a0b5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_20_gram468_run0 : Option (Grid 12) := box30328_20_gram468_run0Rows.map Grid.ofRows
private theorem box30328_20_gram468_run0_eq : (box30328_20_gram464_right.bind (run row30328Orientation.signs 32 0x63b8a8b7a3b753b7a2b5a0b571a58675b07365723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b1a5b073b052a1b0b3a0b2a032a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b0a5b052b3a0b2a0a2b5a0b5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150)) = box30328_20_gram468_run0 := by decide +kernel

private def box30328_20_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram468_run0.bind (run row30328Orientation.signs 32 0x63b8a8b7a3b753b7a2b5a0b571a58675b07365723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b1a5b073b052a1b0b3a0b2a032a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b0a5b052b3a0b2a0a2b5))).map Grid.toRows)
private def box30328_20_gram468_run32 : Option (Grid 12) := box30328_20_gram468_run32Rows.map Grid.ofRows
private theorem box30328_20_gram468_run32_eq : (box30328_20_gram468_run0.bind (run row30328Orientation.signs 32 0x63b8a8b7a3b753b7a2b5a0b571a58675b07365723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b1a5b073b052a1b0b3a0b2a032a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b0a5b052b3a0b2a0a2b5)) = box30328_20_gram468_run32 := by decide +kernel

private def box30328_20_gram468_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram468_run32.bind (run row30328Orientation.signs 32 0x63b8a8b7a3b753b7a2b5a0b571a58675b07365723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0))).map Grid.toRows)
private def box30328_20_gram468_run64 : Option (Grid 12) := box30328_20_gram468_run64Rows.map Grid.ofRows
private theorem box30328_20_gram468_run64_eq : (box30328_20_gram468_run32.bind (run row30328Orientation.signs 32 0x63b8a8b7a3b753b7a2b5a0b571a58675b07365723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0)) = box30328_20_gram468_run64 := by decide +kernel

private def box30328_20_gram468_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram468_run64.bind (run row30328Orientation.signs 6 0x63b8a8b7a3b753b7a2b5a0b5))).map Grid.toRows)
private def box30328_20_gram468_run96 : Option (Grid 12) := box30328_20_gram468_run96Rows.map Grid.ofRows
private theorem box30328_20_gram468_run96_eq : (box30328_20_gram468_run64.bind (run row30328Orientation.signs 6 0x63b8a8b7a3b753b7a2b5a0b5)) = box30328_20_gram468_run96 := by decide +kernel

private theorem box30328_20_gram468_run : box30328_20_gram464_right.bind (run row30328Orientation.signs 102 0x63b8a8b7a3b753b7a2b5a0b571a58675b07365723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b1a5b073b052a1b0b3a0b2a032a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b0a5b052b3a0b2a0a2b5a0b5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150) = box30328_20_gram468_run96 :=
  run_from_eq row30328Orientation.signs 32 70 0x63b8a8b7a3b753b7a2b5a0b571a58675b07365723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b1a5b073b052a1b0b3a0b2a032a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b0a5b052b3a0b2a0a2b5a0b5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150 box30328_20_gram468_run0_eq (run_from_eq row30328Orientation.signs 32 38 0x63b8a8b7a3b753b7a2b5a0b571a58675b07365723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b1a5b073b052a1b0b3a0b2a032a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b0a5b052b3a0b2a0a2b5 box30328_20_gram468_run32_eq (run_from_eq row30328Orientation.signs 32 6 0x63b8a8b7a3b753b7a2b5a0b571a58675b07365723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0 box30328_20_gram468_run64_eq (box30328_20_gram468_run96_eq)))

private def box30328_20_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram468_run96 0 0 0 7 (127490167093844) false).map Grid.toRows)
private def box30328_20_gram468_left : Option (Grid 12) := box30328_20_gram468_leftRows.map Grid.ofRows
private theorem box30328_20_gram468_left_eq : splitChild? row30328Orientation.signs box30328_20_gram468_run96 0 0 0 7 (127490167093844) false = box30328_20_gram468_left := by decide +kernel

private def box30328_20_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram468_run96 0 0 0 7 (127490167093844) true).map Grid.toRows)
private def box30328_20_gram468_right : Option (Grid 12) := box30328_20_gram468_rightRows.map Grid.ofRows
private theorem box30328_20_gram468_right_eq : splitChild? row30328Orientation.signs box30328_20_gram468_run96 0 0 0 7 (127490167093844) true = box30328_20_gram468_right := by decide +kernel

private def box30328_20_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram468_left.bind (run row30328Orientation.signs 29 0x76535382653232a063b853a782b6a2b5b27586538253a3726372a0726532b3a05310321063b8867582a3a8536572a37272a03170823071305310))).map Grid.toRows)
private def box30328_20_gram469_run0 : Option (Grid 12) := box30328_20_gram469_run0Rows.map Grid.ofRows
private theorem box30328_20_gram469_run0_eq : (box30328_20_gram468_left.bind (run row30328Orientation.signs 29 0x76535382653232a063b853a782b6a2b5b27586538253a3726372a0726532b3a05310321063b8867582a3a8536572a37272a03170823071305310)) = box30328_20_gram469_run0 := by decide +kernel

private theorem box30328_20_gram469_run : box30328_20_gram468_left.bind (run row30328Orientation.signs 29 0x76535382653232a063b853a782b6a2b5b27586538253a3726372a0726532b3a05310321063b8867582a3a8536572a37272a03170823071305310) = box30328_20_gram469_run0 :=
  box30328_20_gram469_run0_eq

def box30328_20_gram469 : Tree 12 := .close 29 0x76535382653232a063b853a782b6a2b5b27586538253a3726372a0726532b3a05310321063b8867582a3a8536572a37272a03170823071305310
private theorem box30328_20_gram469_checked : box30328_20_gram469.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram468_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram469_run (by decide +kernel)

private def box30328_20_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram468_right.bind (run row30328Orientation.signs 32 0x6073605263b86583637286a065a0b3a072a032a0531063b8a8b7a0b5b0a58673a0738073a8538753a6726572a372637231726072b052b3a0b2a072a032a072305310))).map Grid.toRows)
private def box30328_20_gram470_run0 : Option (Grid 12) := box30328_20_gram470_run0Rows.map Grid.ofRows
private theorem box30328_20_gram470_run0_eq : (box30328_20_gram468_right.bind (run row30328Orientation.signs 32 0x6073605263b86583637286a065a0b3a072a032a0531063b8a8b7a0b5b0a58673a0738073a8538753a6726572a372637231726072b052b3a0b2a072a032a072305310)) = box30328_20_gram470_run0 := by decide +kernel

private def box30328_20_gram470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram470_run0.bind (run row30328Orientation.signs 1 0x6073))).map Grid.toRows)
private def box30328_20_gram470_run32 : Option (Grid 12) := box30328_20_gram470_run32Rows.map Grid.ofRows
private theorem box30328_20_gram470_run32_eq : (box30328_20_gram470_run0.bind (run row30328Orientation.signs 1 0x6073)) = box30328_20_gram470_run32 := by decide +kernel

private theorem box30328_20_gram470_run : box30328_20_gram468_right.bind (run row30328Orientation.signs 33 0x6073605263b86583637286a065a0b3a072a032a0531063b8a8b7a0b5b0a58673a0738073a8538753a6726572a372637231726072b052b3a0b2a072a032a072305310) = box30328_20_gram470_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x6073605263b86583637286a065a0b3a072a032a0531063b8a8b7a0b5b0a58673a0738073a8538753a6726572a372637231726072b052b3a0b2a072a032a072305310 box30328_20_gram470_run0_eq (box30328_20_gram470_run32_eq)

def box30328_20_gram470 : Tree 12 := .close 33 0x6073605263b86583637286a065a0b3a072a032a0531063b8a8b7a0b5b0a58673a0738073a8538753a6726572a372637231726072b052b3a0b2a072a032a072305310
private theorem box30328_20_gram470_checked : box30328_20_gram470.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram468_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram470_run (by decide +kernel)

def box30328_20_gram468 : Tree 12 := .split 102 0x63b8a8b7a3b753b7a2b5a0b571a58675b07365723172b052a1b0b3a0b2a072a032a07130a3b7a2b5a0b5b1a571a5b0733172b052a1b0b3a0b2a0a3b7a2b5a0b5b1a571a5b073b052a1b0b3a0b2a0a3b7a2b5a0b5b1a5b073b052a1b0b3a0b2a032a0a3b7a2b5a0b5b073b052b3a0b2a0a3b7a2b5a0b5b052b3a0b2a0a3b7a2b5a0b5b0a5b052b3a0b2a0a2b5a0b5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a0b5b0a5a372b052b2a072a0a0b5b0a5b0522150 0 7 (127490167093844) box30328_20_gram469 box30328_20_gram470
private theorem box30328_20_gram468_checked : box30328_20_gram468.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram464_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram468_run box30328_20_gram468_left_eq box30328_20_gram468_right_eq box30328_20_gram469_checked box30328_20_gram470_checked

def box30328_20_gram464 : Tree 12 := .split 7 0xa0b565a7b3a7b0a7b2a687b5ba75 0 5 (150397822255976) box30328_20_gram465 box30328_20_gram468
private theorem box30328_20_gram464_checked : box30328_20_gram464.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram458_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram464_run box30328_20_gram464_left_eq box30328_20_gram464_right_eq box30328_20_gram465_checked box30328_20_gram468_checked

def box30328_20_gram458 : Tree 12 := .split 2 0x63723270 5 7 (-144259190227577) box30328_20_gram459 box30328_20_gram464
private theorem box30328_20_gram458_checked : box30328_20_gram458.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram457_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram458_run box30328_20_gram458_left_eq box30328_20_gram458_right_eq box30328_20_gram459_checked box30328_20_gram464_checked

private def box30328_20_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram457_right.bind (run row30328Orientation.signs 32 0x63b8b376b076865065a063706572a072605272a06572a07272a0a07272a0a07286a072a0a873a672a372a072605272a065726372a0723270a85072a6a0738073a6727230))).map Grid.toRows)
private def box30328_20_gram471_run0 : Option (Grid 12) := box30328_20_gram471_run0Rows.map Grid.ofRows
private theorem box30328_20_gram471_run0_eq : (box30328_20_gram457_right.bind (run row30328Orientation.signs 32 0x63b8b376b076865065a063706572a072605272a06572a07272a0a07272a0a07286a072a0a873a672a372a072605272a065726372a0723270a85072a6a0738073a6727230)) = box30328_20_gram471_run0 := by decide +kernel

private def box30328_20_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram471_run0.bind (run row30328Orientation.signs 2 0x63b8b376))).map Grid.toRows)
private def box30328_20_gram471_run32 : Option (Grid 12) := box30328_20_gram471_run32Rows.map Grid.ofRows
private theorem box30328_20_gram471_run32_eq : (box30328_20_gram471_run0.bind (run row30328Orientation.signs 2 0x63b8b376)) = box30328_20_gram471_run32 := by decide +kernel

private theorem box30328_20_gram471_run : box30328_20_gram457_right.bind (run row30328Orientation.signs 34 0x63b8b376b076865065a063706572a072605272a06572a07272a0a07272a0a07286a072a0a873a672a372a072605272a065726372a0723270a85072a6a0738073a6727230) = box30328_20_gram471_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x63b8b376b076865065a063706572a072605272a06572a07272a0a07272a0a07286a072a0a873a672a372a072605272a065726372a0723270a85072a6a0738073a6727230 box30328_20_gram471_run0_eq (box30328_20_gram471_run32_eq)

private def box30328_20_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram471_run32 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram471_left : Option (Grid 12) := box30328_20_gram471_leftRows.map Grid.ofRows
private theorem box30328_20_gram471_left_eq : splitChild? row30328Orientation.signs box30328_20_gram471_run32 0 0 5 7 (-144259190227577) false = box30328_20_gram471_left := by decide +kernel

private def box30328_20_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram471_run32 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram471_right : Option (Grid 12) := box30328_20_gram471_rightRows.map Grid.ofRows
private theorem box30328_20_gram471_right_eq : splitChild? row30328Orientation.signs box30328_20_gram471_run32 0 0 5 7 (-144259190227577) true = box30328_20_gram471_right := by decide +kernel

private def box30328_20_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram471_left.bind (run row30328Orientation.signs 31 0x80656583807363725372605287b086b086a053a032a0a230652063b860b880b6a0b5b3a5b0a5ba75b075867380736572a372637260525370327087507250))).map Grid.toRows)
private def box30328_20_gram472_run0 : Option (Grid 12) := box30328_20_gram472_run0Rows.map Grid.ofRows
private theorem box30328_20_gram472_run0_eq : (box30328_20_gram471_left.bind (run row30328Orientation.signs 31 0x80656583807363725372605287b086b086a053a032a0a230652063b860b880b6a0b5b3a5b0a5ba75b075867380736572a372637260525370327087507250)) = box30328_20_gram472_run0 := by decide +kernel

private theorem box30328_20_gram472_run : box30328_20_gram471_left.bind (run row30328Orientation.signs 31 0x80656583807363725372605287b086b086a053a032a0a230652063b860b880b6a0b5b3a5b0a5ba75b075867380736572a372637260525370327087507250) = box30328_20_gram472_run0 :=
  box30328_20_gram472_run0_eq

def box30328_20_gram472 : Tree 12 := .close 31 0x80656583807363725372605287b086b086a053a032a0a230652063b860b880b6a0b5b3a5b0a5ba75b075867380736572a372637260525370327087507250
private theorem box30328_20_gram472_checked : box30328_20_gram472.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram471_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram472_run (by decide +kernel)

private def box30328_20_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram471_right.bind (run row30328Orientation.signs 31 0x763063b86073605286a0b3a063b8a8b7b376a0b58073a6726572a372b052a8b087b086a0b2a072a032a063b8a8b7b3a7b2a7b0a787b5a0b5b0a5ba75a672))).map Grid.toRows)
private def box30328_20_gram473_run0 : Option (Grid 12) := box30328_20_gram473_run0Rows.map Grid.ofRows
private theorem box30328_20_gram473_run0_eq : (box30328_20_gram471_right.bind (run row30328Orientation.signs 31 0x763063b86073605286a0b3a063b8a8b7b376a0b58073a6726572a372b052a8b087b086a0b2a072a032a063b8a8b7b3a7b2a7b0a787b5a0b5b0a5ba75a672)) = box30328_20_gram473_run0 := by decide +kernel

private theorem box30328_20_gram473_run : box30328_20_gram471_right.bind (run row30328Orientation.signs 31 0x763063b86073605286a0b3a063b8a8b7b376a0b58073a6726572a372b052a8b087b086a0b2a072a032a063b8a8b7b3a7b2a7b0a787b5a0b5b0a5ba75a672) = box30328_20_gram473_run0 :=
  box30328_20_gram473_run0_eq

def box30328_20_gram473 : Tree 12 := .close 31 0x763063b86073605286a0b3a063b8a8b7b376a0b58073a6726572a372b052a8b087b086a0b2a072a032a063b8a8b7b3a7b2a7b0a787b5a0b5b0a5ba75a672
private theorem box30328_20_gram473_checked : box30328_20_gram473.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram471_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram473_run (by decide +kernel)

def box30328_20_gram471 : Tree 12 := .split 34 0x63b8b376b076865065a063706572a072605272a06572a07272a0a07272a0a07286a072a0a873a672a372a072605272a065726372a0723270a85072a6a0738073a6727230 5 7 (-144259190227577) box30328_20_gram472 box30328_20_gram473
private theorem box30328_20_gram471_checked : box30328_20_gram471.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram457_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram471_run box30328_20_gram471_left_eq box30328_20_gram471_right_eq box30328_20_gram472_checked box30328_20_gram473_checked

def box30328_20_gram457 : Tree 12 := .split 0 0x0 0 7 (138943994674910) box30328_20_gram458 box30328_20_gram471
theorem box30328_20_gram457_checked : box30328_20_gram457.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram439_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram457_run box30328_20_gram457_left_eq box30328_20_gram457_right_eq box30328_20_gram458_checked box30328_20_gram471_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
