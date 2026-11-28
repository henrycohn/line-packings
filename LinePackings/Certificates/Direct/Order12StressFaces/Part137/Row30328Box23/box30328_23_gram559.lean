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
private theorem box30328_23_gram559_run : box30328_23_gram505_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram505_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram505_right

private def box30328_23_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram505_right 0 0 0 7 (162676291391895) false).map Grid.toRows)
private def box30328_23_gram559_left : Option (Grid 12) := box30328_23_gram559_leftRows.map Grid.ofRows
private theorem box30328_23_gram559_left_eq : splitChild? row30328Orientation.signs box30328_23_gram505_right 0 0 0 7 (162676291391895) false = box30328_23_gram559_left := by decide +kernel

private def box30328_23_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram505_right 0 0 0 7 (162676291391895) true).map Grid.toRows)
private def box30328_23_gram559_right : Option (Grid 12) := box30328_23_gram559_rightRows.map Grid.ofRows
private theorem box30328_23_gram559_right_eq : splitChild? row30328Orientation.signs box30328_23_gram505_right 0 0 0 7 (162676291391895) true = box30328_23_gram559_right := by decide +kernel

private def box30328_23_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram559_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_23_gram560_run0 : Option (Grid 12) := box30328_23_gram560_run0Rows.map Grid.ofRows
private theorem box30328_23_gram560_run0_eq : (box30328_23_gram559_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_23_gram560_run0 := by decide +kernel

private theorem box30328_23_gram560_run : box30328_23_gram559_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_23_gram560_run0 :=
  box30328_23_gram560_run0_eq

private def box30328_23_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram560_run0 0 0 5 7 (-166691653488424) false).map Grid.toRows)
private def box30328_23_gram560_left : Option (Grid 12) := box30328_23_gram560_leftRows.map Grid.ofRows
private theorem box30328_23_gram560_left_eq : splitChild? row30328Orientation.signs box30328_23_gram560_run0 0 0 5 7 (-166691653488424) false = box30328_23_gram560_left := by decide +kernel

private def box30328_23_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram560_run0 0 0 5 7 (-166691653488424) true).map Grid.toRows)
private def box30328_23_gram560_right : Option (Grid 12) := box30328_23_gram560_rightRows.map Grid.ofRows
private theorem box30328_23_gram560_right_eq : splitChild? row30328Orientation.signs box30328_23_gram560_run0 0 0 5 7 (-166691653488424) true = box30328_23_gram560_right := by decide +kernel

private def box30328_23_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram560_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram561_run0 : Option (Grid 12) := box30328_23_gram561_run0Rows.map Grid.ofRows
private theorem box30328_23_gram561_run0_eq : (box30328_23_gram560_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram561_run0 := by decide +kernel

private theorem box30328_23_gram561_run : box30328_23_gram560_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram561_run0 :=
  box30328_23_gram561_run0_eq

def box30328_23_gram561 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram561_checked : box30328_23_gram561.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram560_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram561_run (by decide +kernel)

private def box30328_23_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram560_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_23_gram562_run0 : Option (Grid 12) := box30328_23_gram562_run0Rows.map Grid.ofRows
private theorem box30328_23_gram562_run0_eq : (box30328_23_gram560_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_23_gram562_run0 := by decide +kernel

private theorem box30328_23_gram562_run : box30328_23_gram560_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_23_gram562_run0 :=
  box30328_23_gram562_run0_eq

private def box30328_23_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram562_run0 0 0 0 5 (185448702706801) false).map Grid.toRows)
private def box30328_23_gram562_left : Option (Grid 12) := box30328_23_gram562_leftRows.map Grid.ofRows
private theorem box30328_23_gram562_left_eq : splitChild? row30328Orientation.signs box30328_23_gram562_run0 0 0 0 5 (185448702706801) false = box30328_23_gram562_left := by decide +kernel

private def box30328_23_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram562_run0 0 0 0 5 (185448702706801) true).map Grid.toRows)
private def box30328_23_gram562_right : Option (Grid 12) := box30328_23_gram562_rightRows.map Grid.ofRows
private theorem box30328_23_gram562_right_eq : splitChild? row30328Orientation.signs box30328_23_gram562_run0 0 0 0 5 (185448702706801) true = box30328_23_gram562_right := by decide +kernel

private def box30328_23_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram562_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_23_gram563_run0 : Option (Grid 12) := box30328_23_gram563_run0Rows.map Grid.ofRows
private theorem box30328_23_gram563_run0_eq : (box30328_23_gram562_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_23_gram563_run0 := by decide +kernel

private theorem box30328_23_gram563_run : box30328_23_gram562_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_23_gram563_run0 :=
  box30328_23_gram563_run0_eq

private def box30328_23_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram563_run0 0 0 0 7 (139903880076989) false).map Grid.toRows)
private def box30328_23_gram563_left : Option (Grid 12) := box30328_23_gram563_leftRows.map Grid.ofRows
private theorem box30328_23_gram563_left_eq : splitChild? row30328Orientation.signs box30328_23_gram563_run0 0 0 0 7 (139903880076989) false = box30328_23_gram563_left := by decide +kernel

private def box30328_23_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram563_run0 0 0 0 7 (139903880076989) true).map Grid.toRows)
private def box30328_23_gram563_right : Option (Grid 12) := box30328_23_gram563_rightRows.map Grid.ofRows
private theorem box30328_23_gram563_right_eq : splitChild? row30328Orientation.signs box30328_23_gram563_run0 0 0 0 7 (139903880076989) true = box30328_23_gram563_right := by decide +kernel

private def box30328_23_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram563_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b0a5b0a73270))).map Grid.toRows)
private def box30328_23_gram564_run0 : Option (Grid 12) := box30328_23_gram564_run0Rows.map Grid.ofRows
private theorem box30328_23_gram564_run0_eq : (box30328_23_gram563_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b0a5b0a73270)) = box30328_23_gram564_run0 := by decide +kernel

private theorem box30328_23_gram564_run : box30328_23_gram563_left.bind (run row30328Orientation.signs 5 0x72a0a0b5b0a5b0a73270) = box30328_23_gram564_run0 :=
  box30328_23_gram564_run0_eq

private def box30328_23_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram564_run0 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram564_left : Option (Grid 12) := box30328_23_gram564_leftRows.map Grid.ofRows
private theorem box30328_23_gram564_left_eq : splitChild? row30328Orientation.signs box30328_23_gram564_run0 0 0 5 7 (-145926923221783) false = box30328_23_gram564_left := by decide +kernel

private def box30328_23_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram564_run0 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram564_right : Option (Grid 12) := box30328_23_gram564_rightRows.map Grid.ofRows
private theorem box30328_23_gram564_right_eq : splitChild? row30328Orientation.signs box30328_23_gram564_run0 0 0 5 7 (-145926923221783) true = box30328_23_gram564_right := by decide +kernel

private def box30328_23_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram564_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram565_run0 : Option (Grid 12) := box30328_23_gram565_run0Rows.map Grid.ofRows
private theorem box30328_23_gram565_run0_eq : (box30328_23_gram564_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram565_run0 := by decide +kernel

private theorem box30328_23_gram565_run : box30328_23_gram564_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram565_run0 :=
  box30328_23_gram565_run0_eq

def box30328_23_gram565 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram565_checked : box30328_23_gram565.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram564_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram565_run (by decide +kernel)

private def box30328_23_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram564_right.bind (run row30328Orientation.signs 32 0x8520827672858675876580737263825380528732653287b032a087306520531063b853a782b6a2b58673807360738253b3a2a3726372805287b0b2a082a072a032a03120531063b853a782b6a2b5a0b5b0a58073b3a2a3723172b0528052a8b087b086a0b2a082a072a032a07130312082b6a2b5a0b571a5b0a5a8758073a372b0526052a8b087b0a1b086a0b2a072a032a0a8b7b3a7a2b5a0b5b0a58073a6726572a372b0526052a8b087b0b2a072a032a065a7b0a7a0b5b0a5ba75b0756572a372))).map Grid.toRows)
private def box30328_23_gram566_run0 : Option (Grid 12) := box30328_23_gram566_run0Rows.map Grid.ofRows
private theorem box30328_23_gram566_run0_eq : (box30328_23_gram564_right.bind (run row30328Orientation.signs 32 0x8520827672858675876580737263825380528732653287b032a087306520531063b853a782b6a2b58673807360738253b3a2a3726372805287b0b2a082a072a032a03120531063b853a782b6a2b5a0b5b0a58073b3a2a3723172b0528052a8b087b086a0b2a082a072a032a07130312082b6a2b5a0b571a5b0a5a8758073a372b0526052a8b087b0a1b086a0b2a072a032a0a8b7b3a7a2b5a0b5b0a58073a6726572a372b0526052a8b087b0b2a072a032a065a7b0a7a0b5b0a5ba75b0756572a372)) = box30328_23_gram566_run0 := by decide +kernel

private def box30328_23_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram566_run0.bind (run row30328Orientation.signs 32 0x8520827672858675876580737263825380528732653287b032a087306520531063b853a782b6a2b58673807360738253b3a2a3726372805287b0b2a082a072a032a03120531063b853a782b6a2b5a0b5b0a58073b3a2a3723172b0528052a8b087b086a0b2a082a072a032a07130312082b6a2b5a0b571a5b0a5a8758073a372b052))).map Grid.toRows)
private def box30328_23_gram566_run32 : Option (Grid 12) := box30328_23_gram566_run32Rows.map Grid.ofRows
private theorem box30328_23_gram566_run32_eq : (box30328_23_gram566_run0.bind (run row30328Orientation.signs 32 0x8520827672858675876580737263825380528732653287b032a087306520531063b853a782b6a2b58673807360738253b3a2a3726372805287b0b2a082a072a032a03120531063b853a782b6a2b5a0b5b0a58073b3a2a3723172b0528052a8b087b086a0b2a082a072a032a07130312082b6a2b5a0b571a5b0a5a8758073a372b052)) = box30328_23_gram566_run32 := by decide +kernel

private def box30328_23_gram566_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram566_run32.bind (run row30328Orientation.signs 32 0x8520827672858675876580737263825380528732653287b032a087306520531063b853a782b6a2b58673807360738253b3a2a3726372805287b0b2a082a072a032a0))).map Grid.toRows)
private def box30328_23_gram566_run64 : Option (Grid 12) := box30328_23_gram566_run64Rows.map Grid.ofRows
private theorem box30328_23_gram566_run64_eq : (box30328_23_gram566_run32.bind (run row30328Orientation.signs 32 0x8520827672858675876580737263825380528732653287b032a087306520531063b853a782b6a2b58673807360738253b3a2a3726372805287b0b2a082a072a032a0)) = box30328_23_gram566_run64 := by decide +kernel

private def box30328_23_gram566_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram566_run64.bind (run row30328Orientation.signs 1 0x8520))).map Grid.toRows)
private def box30328_23_gram566_run96 : Option (Grid 12) := box30328_23_gram566_run96Rows.map Grid.ofRows
private theorem box30328_23_gram566_run96_eq : (box30328_23_gram566_run64.bind (run row30328Orientation.signs 1 0x8520)) = box30328_23_gram566_run96 := by decide +kernel

private theorem box30328_23_gram566_run : box30328_23_gram564_right.bind (run row30328Orientation.signs 97 0x8520827672858675876580737263825380528732653287b032a087306520531063b853a782b6a2b58673807360738253b3a2a3726372805287b0b2a082a072a032a03120531063b853a782b6a2b5a0b5b0a58073b3a2a3723172b0528052a8b087b086a0b2a082a072a032a07130312082b6a2b5a0b571a5b0a5a8758073a372b0526052a8b087b0a1b086a0b2a072a032a0a8b7b3a7a2b5a0b5b0a58073a6726572a372b0526052a8b087b0b2a072a032a065a7b0a7a0b5b0a5ba75b0756572a372) = box30328_23_gram566_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x8520827672858675876580737263825380528732653287b032a087306520531063b853a782b6a2b58673807360738253b3a2a3726372805287b0b2a082a072a032a03120531063b853a782b6a2b5a0b5b0a58073b3a2a3723172b0528052a8b087b086a0b2a082a072a032a07130312082b6a2b5a0b571a5b0a5a8758073a372b0526052a8b087b0a1b086a0b2a072a032a0a8b7b3a7a2b5a0b5b0a58073a6726572a372b0526052a8b087b0b2a072a032a065a7b0a7a0b5b0a5ba75b0756572a372 box30328_23_gram566_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x8520827672858675876580737263825380528732653287b032a087306520531063b853a782b6a2b58673807360738253b3a2a3726372805287b0b2a082a072a032a03120531063b853a782b6a2b5a0b5b0a58073b3a2a3723172b0528052a8b087b086a0b2a082a072a032a07130312082b6a2b5a0b571a5b0a5a8758073a372b052 box30328_23_gram566_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x8520827672858675876580737263825380528732653287b032a087306520531063b853a782b6a2b58673807360738253b3a2a3726372805287b0b2a082a072a032a0 box30328_23_gram566_run64_eq (box30328_23_gram566_run96_eq)))

def box30328_23_gram566 : Tree 12 := .close 97 0x8520827672858675876580737263825380528732653287b032a087306520531063b853a782b6a2b58673807360738253b3a2a3726372805287b0b2a082a072a032a03120531063b853a782b6a2b5a0b5b0a58073b3a2a3723172b0528052a8b087b086a0b2a082a072a032a07130312082b6a2b5a0b571a5b0a5a8758073a372b0526052a8b087b0a1b086a0b2a072a032a0a8b7b3a7a2b5a0b5b0a58073a6726572a372b0526052a8b087b0b2a072a032a065a7b0a7a0b5b0a5ba75b0756572a372
private theorem box30328_23_gram566_checked : box30328_23_gram566.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram564_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram566_run (by decide +kernel)

def box30328_23_gram564 : Tree 12 := .split 5 0x72a0a0b5b0a5b0a73270 5 7 (-145926923221783) box30328_23_gram565 box30328_23_gram566
private theorem box30328_23_gram564_checked : box30328_23_gram564.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram563_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram564_run box30328_23_gram564_left_eq box30328_23_gram564_right_eq box30328_23_gram565_checked box30328_23_gram566_checked

private def box30328_23_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram563_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram567_run0 : Option (Grid 12) := box30328_23_gram567_run0Rows.map Grid.ofRows
private theorem box30328_23_gram567_run0_eq : (box30328_23_gram563_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram567_run0 := by decide +kernel

private theorem box30328_23_gram567_run : box30328_23_gram563_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram567_run0 :=
  box30328_23_gram567_run0_eq

def box30328_23_gram567 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram567_checked : box30328_23_gram567.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram563_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram567_run (by decide +kernel)

def box30328_23_gram563 : Tree 12 := .split 1 0x2150 0 7 (139903880076989) box30328_23_gram564 box30328_23_gram567
private theorem box30328_23_gram563_checked : box30328_23_gram563.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram562_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram563_run box30328_23_gram563_left_eq box30328_23_gram563_right_eq box30328_23_gram564_checked box30328_23_gram567_checked

private def box30328_23_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram562_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram568_run0 : Option (Grid 12) := box30328_23_gram568_run0Rows.map Grid.ofRows
private theorem box30328_23_gram568_run0_eq : (box30328_23_gram562_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram568_run0 := by decide +kernel

private theorem box30328_23_gram568_run : box30328_23_gram562_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram568_run0 :=
  box30328_23_gram568_run0_eq

def box30328_23_gram568 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram568_checked : box30328_23_gram568.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram562_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram568_run (by decide +kernel)

def box30328_23_gram562 : Tree 12 := .split 1 0xba75 0 5 (185448702706801) box30328_23_gram563 box30328_23_gram568
private theorem box30328_23_gram562_checked : box30328_23_gram562.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram560_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram562_run box30328_23_gram562_left_eq box30328_23_gram562_right_eq box30328_23_gram563_checked box30328_23_gram568_checked

def box30328_23_gram560 : Tree 12 := .split 1 0x8073 5 7 (-166691653488424) box30328_23_gram561 box30328_23_gram562
private theorem box30328_23_gram560_checked : box30328_23_gram560.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram559_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram560_run box30328_23_gram560_left_eq box30328_23_gram560_right_eq box30328_23_gram561_checked box30328_23_gram562_checked

private def box30328_23_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram559_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram569_run0 : Option (Grid 12) := box30328_23_gram569_run0Rows.map Grid.ofRows
private theorem box30328_23_gram569_run0_eq : (box30328_23_gram559_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram569_run0 := by decide +kernel

private theorem box30328_23_gram569_run : box30328_23_gram559_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram569_run0 :=
  box30328_23_gram569_run0_eq

def box30328_23_gram569 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram569_checked : box30328_23_gram569.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram559_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram569_run (by decide +kernel)

def box30328_23_gram559 : Tree 12 := .split 0 0x0 0 7 (162676291391895) box30328_23_gram560 box30328_23_gram569
theorem box30328_23_gram559_checked : box30328_23_gram559.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram505_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram559_run box30328_23_gram559_left_eq box30328_23_gram559_right_eq box30328_23_gram560_checked box30328_23_gram569_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
