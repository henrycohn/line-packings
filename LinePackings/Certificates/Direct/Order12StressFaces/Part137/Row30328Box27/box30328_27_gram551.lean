module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram541_right.bind (run row30328Orientation.signs 2 0xba75b075))).map Grid.toRows)
private def box30328_27_gram551_run0 : Option (Grid 12) := box30328_27_gram551_run0Rows.map Grid.ofRows
private theorem box30328_27_gram551_run0_eq : (box30328_27_gram541_right.bind (run row30328Orientation.signs 2 0xba75b075)) = box30328_27_gram551_run0 := by decide +kernel

private theorem box30328_27_gram551_run : box30328_27_gram541_right.bind (run row30328Orientation.signs 2 0xba75b075) = box30328_27_gram551_run0 :=
  box30328_27_gram551_run0_eq

private def box30328_27_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram551_run0 0 0 0 5 (197664367016987) false).map Grid.toRows)
private def box30328_27_gram551_left : Option (Grid 12) := box30328_27_gram551_leftRows.map Grid.ofRows
private theorem box30328_27_gram551_left_eq : splitChild? row30328Orientation.signs box30328_27_gram551_run0 0 0 0 5 (197664367016987) false = box30328_27_gram551_left := by decide +kernel

private def box30328_27_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram551_run0 0 0 0 5 (197664367016987) true).map Grid.toRows)
private def box30328_27_gram551_right : Option (Grid 12) := box30328_27_gram551_rightRows.map Grid.ofRows
private theorem box30328_27_gram551_right_eq : splitChild? row30328Orientation.signs box30328_27_gram551_run0 0 0 0 5 (197664367016987) true = box30328_27_gram551_right := by decide +kernel

private def box30328_27_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram551_left.bind (run row30328Orientation.signs 4 0xa0b5a152b2512150))).map Grid.toRows)
private def box30328_27_gram552_run0 : Option (Grid 12) := box30328_27_gram552_run0Rows.map Grid.ofRows
private theorem box30328_27_gram552_run0_eq : (box30328_27_gram551_left.bind (run row30328Orientation.signs 4 0xa0b5a152b2512150)) = box30328_27_gram552_run0 := by decide +kernel

private theorem box30328_27_gram552_run : box30328_27_gram551_left.bind (run row30328Orientation.signs 4 0xa0b5a152b2512150) = box30328_27_gram552_run0 :=
  box30328_27_gram552_run0_eq

private def box30328_27_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram552_run0 0 0 0 7 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram552_left : Option (Grid 12) := box30328_27_gram552_leftRows.map Grid.ofRows
private theorem box30328_27_gram552_left_eq : splitChild? row30328Orientation.signs box30328_27_gram552_run0 0 0 0 7 (84708178831131) false = box30328_27_gram552_left := by decide +kernel

private def box30328_27_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram552_run0 0 0 0 7 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram552_right : Option (Grid 12) := box30328_27_gram552_rightRows.map Grid.ofRows
private theorem box30328_27_gram552_right_eq : splitChild? row30328Orientation.signs box30328_27_gram552_run0 0 0 0 7 (84708178831131) true = box30328_27_gram552_right := by decide +kernel

private def box30328_27_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram552_left.bind (run row30328Orientation.signs 9 0xa672b052b2a0b052b2a072b5a0b5b0a5b052))).map Grid.toRows)
private def box30328_27_gram553_run0 : Option (Grid 12) := box30328_27_gram553_run0Rows.map Grid.ofRows
private theorem box30328_27_gram553_run0_eq : (box30328_27_gram552_left.bind (run row30328Orientation.signs 9 0xa672b052b2a0b052b2a072b5a0b5b0a5b052)) = box30328_27_gram553_run0 := by decide +kernel

private theorem box30328_27_gram553_run : box30328_27_gram552_left.bind (run row30328Orientation.signs 9 0xa672b052b2a0b052b2a072b5a0b5b0a5b052) = box30328_27_gram553_run0 :=
  box30328_27_gram553_run0_eq

private def box30328_27_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram553_run0 0 0 5 7 (-138108729979313) false).map Grid.toRows)
private def box30328_27_gram553_left : Option (Grid 12) := box30328_27_gram553_leftRows.map Grid.ofRows
private theorem box30328_27_gram553_left_eq : splitChild? row30328Orientation.signs box30328_27_gram553_run0 0 0 5 7 (-138108729979313) false = box30328_27_gram553_left := by decide +kernel

private def box30328_27_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram553_run0 0 0 5 7 (-138108729979313) true).map Grid.toRows)
private def box30328_27_gram553_right : Option (Grid 12) := box30328_27_gram553_rightRows.map Grid.ofRows
private theorem box30328_27_gram553_right_eq : splitChild? row30328Orientation.signs box30328_27_gram553_run0 0 0 5 7 (-138108729979313) true = box30328_27_gram553_right := by decide +kernel

private def box30328_27_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram553_left.bind (run row30328Orientation.signs 32 0x2076768572858675607387637263657260728732653272a0637082708730763063b882b680b6b3a58673807387536072a051a1b072a0b3105310321063b8a2b5b1a58673a072b052b071a05187b0a1b0b2a063703170b31063b8b3a7a2b5b1a5b275a1758673a3723172a0726072b052b271b071a0516370327071207210a2b572b5b1a571a5b275a175a1726072b2717120721072b571a56372a1b0b2a0b0a772b5a0b5b0a5ba758753537032707250))).map Grid.toRows)
private def box30328_27_gram554_run0 : Option (Grid 12) := box30328_27_gram554_run0Rows.map Grid.ofRows
private theorem box30328_27_gram554_run0_eq : (box30328_27_gram553_left.bind (run row30328Orientation.signs 32 0x2076768572858675607387637263657260728732653272a0637082708730763063b882b680b6b3a58673807387536072a051a1b072a0b3105310321063b8a2b5b1a58673a072b052b071a05187b0a1b0b2a063703170b31063b8b3a7a2b5b1a5b275a1758673a3723172a0726072b052b271b071a0516370327071207210a2b572b5b1a571a5b275a175a1726072b2717120721072b571a56372a1b0b2a0b0a772b5a0b5b0a5ba758753537032707250)) = box30328_27_gram554_run0 := by decide +kernel

private def box30328_27_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram554_run0.bind (run row30328Orientation.signs 32 0x2076768572858675607387637263657260728732653272a0637082708730763063b882b680b6b3a58673807387536072a051a1b072a0b3105310321063b8a2b5b1a58673a072b052b071a05187b0a1b0b2a063703170b31063b8b3a7a2b5b1a5b275a1758673a3723172a0726072b052))).map Grid.toRows)
private def box30328_27_gram554_run32 : Option (Grid 12) := box30328_27_gram554_run32Rows.map Grid.ofRows
private theorem box30328_27_gram554_run32_eq : (box30328_27_gram554_run0.bind (run row30328Orientation.signs 32 0x2076768572858675607387637263657260728732653272a0637082708730763063b882b680b6b3a58673807387536072a051a1b072a0b3105310321063b8a2b5b1a58673a072b052b071a05187b0a1b0b2a063703170b31063b8b3a7a2b5b1a5b275a1758673a3723172a0726072b052)) = box30328_27_gram554_run32 := by decide +kernel

private def box30328_27_gram554_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram554_run32.bind (run row30328Orientation.signs 24 0x2076768572858675607387637263657260728732653272a0637082708730763063b882b680b6b3a58673807387536072))).map Grid.toRows)
private def box30328_27_gram554_run64 : Option (Grid 12) := box30328_27_gram554_run64Rows.map Grid.ofRows
private theorem box30328_27_gram554_run64_eq : (box30328_27_gram554_run32.bind (run row30328Orientation.signs 24 0x2076768572858675607387637263657260728732653272a0637082708730763063b882b680b6b3a58673807387536072)) = box30328_27_gram554_run64 := by decide +kernel

private theorem box30328_27_gram554_run : box30328_27_gram553_left.bind (run row30328Orientation.signs 88 0x2076768572858675607387637263657260728732653272a0637082708730763063b882b680b6b3a58673807387536072a051a1b072a0b3105310321063b8a2b5b1a58673a072b052b071a05187b0a1b0b2a063703170b31063b8b3a7a2b5b1a5b275a1758673a3723172a0726072b052b271b071a0516370327071207210a2b572b5b1a571a5b275a175a1726072b2717120721072b571a56372a1b0b2a0b0a772b5a0b5b0a5ba758753537032707250) = box30328_27_gram554_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x2076768572858675607387637263657260728732653272a0637082708730763063b882b680b6b3a58673807387536072a051a1b072a0b3105310321063b8a2b5b1a58673a072b052b071a05187b0a1b0b2a063703170b31063b8b3a7a2b5b1a5b275a1758673a3723172a0726072b052b271b071a0516370327071207210a2b572b5b1a571a5b275a175a1726072b2717120721072b571a56372a1b0b2a0b0a772b5a0b5b0a5ba758753537032707250 box30328_27_gram554_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x2076768572858675607387637263657260728732653272a0637082708730763063b882b680b6b3a58673807387536072a051a1b072a0b3105310321063b8a2b5b1a58673a072b052b071a05187b0a1b0b2a063703170b31063b8b3a7a2b5b1a5b275a1758673a3723172a0726072b052 box30328_27_gram554_run32_eq (box30328_27_gram554_run64_eq))

def box30328_27_gram554 : Tree 12 := .close 88 0x2076768572858675607387637263657260728732653272a0637082708730763063b882b680b6b3a58673807387536072a051a1b072a0b3105310321063b8a2b5b1a58673a072b052b071a05187b0a1b0b2a063703170b31063b8b3a7a2b5b1a5b275a1758673a3723172a0726072b052b271b071a0516370327071207210a2b572b5b1a571a5b275a175a1726072b2717120721072b571a56372a1b0b2a0b0a772b5a0b5b0a5ba758753537032707250
private theorem box30328_27_gram554_checked : box30328_27_gram554.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram553_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram554_run (by decide +kernel)

private def box30328_27_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram553_right.bind (run row30328Orientation.signs 32 0x85767685867587638732653282a06370873076305310321063b8a8b782b680b68673807363703170b31063b887658673b3a26572a37231726072b052b071637032707120721063b8b3a7b376a2b572b5b1a571a58675b275a17587656572607263707210a1b772b571a56372a1726072327071207210b2a6a2b572b571a5ba75))).map Grid.toRows)
private def box30328_27_gram555_run0 : Option (Grid 12) := box30328_27_gram555_run0Rows.map Grid.ofRows
private theorem box30328_27_gram555_run0_eq : (box30328_27_gram553_right.bind (run row30328Orientation.signs 32 0x85767685867587638732653282a06370873076305310321063b8a8b782b680b68673807363703170b31063b887658673b3a26572a37231726072b052b071637032707120721063b8b3a7b376a2b572b5b1a571a58675b275a17587656572607263707210a1b772b571a56372a1726072327071207210b2a6a2b572b571a5ba75)) = box30328_27_gram555_run0 := by decide +kernel

private def box30328_27_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram555_run0.bind (run row30328Orientation.signs 32 0x85767685867587638732653282a06370873076305310321063b8a8b782b680b68673807363703170b31063b887658673b3a26572a37231726072b052b0716370))).map Grid.toRows)
private def box30328_27_gram555_run32 : Option (Grid 12) := box30328_27_gram555_run32Rows.map Grid.ofRows
private theorem box30328_27_gram555_run32_eq : (box30328_27_gram555_run0.bind (run row30328Orientation.signs 32 0x85767685867587638732653282a06370873076305310321063b8a8b782b680b68673807363703170b31063b887658673b3a26572a37231726072b052b0716370)) = box30328_27_gram555_run32 := by decide +kernel

private theorem box30328_27_gram555_run : box30328_27_gram553_right.bind (run row30328Orientation.signs 64 0x85767685867587638732653282a06370873076305310321063b8a8b782b680b68673807363703170b31063b887658673b3a26572a37231726072b052b071637032707120721063b8b3a7b376a2b572b5b1a571a58675b275a17587656572607263707210a1b772b571a56372a1726072327071207210b2a6a2b572b571a5ba75) = box30328_27_gram555_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x85767685867587638732653282a06370873076305310321063b8a8b782b680b68673807363703170b31063b887658673b3a26572a37231726072b052b071637032707120721063b8b3a7b376a2b572b5b1a571a58675b275a17587656572607263707210a1b772b571a56372a1726072327071207210b2a6a2b572b571a5ba75 box30328_27_gram555_run0_eq (box30328_27_gram555_run32_eq)

def box30328_27_gram555 : Tree 12 := .close 64 0x85767685867587638732653282a06370873076305310321063b8a8b782b680b68673807363703170b31063b887658673b3a26572a37231726072b052b071637032707120721063b8b3a7b376a2b572b5b1a571a58675b275a17587656572607263707210a1b772b571a56372a1726072327071207210b2a6a2b572b571a5ba75
private theorem box30328_27_gram555_checked : box30328_27_gram555.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram553_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram555_run (by decide +kernel)

def box30328_27_gram553 : Tree 12 := .split 9 0xa672b052b2a0b052b2a072b5a0b5b0a5b052 5 7 (-138108729979313) box30328_27_gram554 box30328_27_gram555
private theorem box30328_27_gram553_checked : box30328_27_gram553.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram552_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram553_run box30328_27_gram553_left_eq box30328_27_gram553_right_eq box30328_27_gram554_checked box30328_27_gram555_checked

private def box30328_27_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram552_right.bind (run row30328Orientation.signs 32 0x63b8b3768673637063b8b3768673607272a0637063b8b376a2b586736072b05287b0b2a072a0637063b8b376a2b5a0b586736072b05263b8b376b0a58673b2a072a063b8b376a2b5a0b58673637063b8b37686736072b05287b0b2a072a0637063a26072a2b572b571a5b0a5b2a072a0a2b5a0b56372b052b2a072a03270b3a7b0a772b5b0a5a0737250))).map Grid.toRows)
private def box30328_27_gram556_run0 : Option (Grid 12) := box30328_27_gram556_run0Rows.map Grid.ofRows
private theorem box30328_27_gram556_run0_eq : (box30328_27_gram552_right.bind (run row30328Orientation.signs 32 0x63b8b3768673637063b8b3768673607272a0637063b8b376a2b586736072b05287b0b2a072a0637063b8b376a2b5a0b586736072b05263b8b376b0a58673b2a072a063b8b376a2b5a0b58673637063b8b37686736072b05287b0b2a072a0637063a26072a2b572b571a5b0a5b2a072a0a2b5a0b56372b052b2a072a03270b3a7b0a772b5b0a5a0737250)) = box30328_27_gram556_run0 := by decide +kernel

private def box30328_27_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram556_run0.bind (run row30328Orientation.signs 32 0x63b8b3768673637063b8b3768673607272a0637063b8b376a2b586736072b05287b0b2a072a0637063b8b376a2b5a0b586736072b05263b8b376b0a58673b2a072a063b8b376a2b5a0b5))).map Grid.toRows)
private def box30328_27_gram556_run32 : Option (Grid 12) := box30328_27_gram556_run32Rows.map Grid.ofRows
private theorem box30328_27_gram556_run32_eq : (box30328_27_gram556_run0.bind (run row30328Orientation.signs 32 0x63b8b3768673637063b8b3768673607272a0637063b8b376a2b586736072b05287b0b2a072a0637063b8b376a2b5a0b586736072b05263b8b376b0a58673b2a072a063b8b376a2b5a0b5)) = box30328_27_gram556_run32 := by decide +kernel

private def box30328_27_gram556_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram556_run32.bind (run row30328Orientation.signs 5 0x63b8b3768673637063b8))).map Grid.toRows)
private def box30328_27_gram556_run64 : Option (Grid 12) := box30328_27_gram556_run64Rows.map Grid.ofRows
private theorem box30328_27_gram556_run64_eq : (box30328_27_gram556_run32.bind (run row30328Orientation.signs 5 0x63b8b3768673637063b8)) = box30328_27_gram556_run64 := by decide +kernel

private theorem box30328_27_gram556_run : box30328_27_gram552_right.bind (run row30328Orientation.signs 69 0x63b8b3768673637063b8b3768673607272a0637063b8b376a2b586736072b05287b0b2a072a0637063b8b376a2b5a0b586736072b05263b8b376b0a58673b2a072a063b8b376a2b5a0b58673637063b8b37686736072b05287b0b2a072a0637063a26072a2b572b571a5b0a5b2a072a0a2b5a0b56372b052b2a072a03270b3a7b0a772b5b0a5a0737250) = box30328_27_gram556_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x63b8b3768673637063b8b3768673607272a0637063b8b376a2b586736072b05287b0b2a072a0637063b8b376a2b5a0b586736072b05263b8b376b0a58673b2a072a063b8b376a2b5a0b58673637063b8b37686736072b05287b0b2a072a0637063a26072a2b572b571a5b0a5b2a072a0a2b5a0b56372b052b2a072a03270b3a7b0a772b5b0a5a0737250 box30328_27_gram556_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x63b8b3768673637063b8b3768673607272a0637063b8b376a2b586736072b05287b0b2a072a0637063b8b376a2b5a0b586736072b05263b8b376b0a58673b2a072a063b8b376a2b5a0b5 box30328_27_gram556_run32_eq (box30328_27_gram556_run64_eq))

private def box30328_27_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram556_run64 0 0 5 7 (-138108729979313) false).map Grid.toRows)
private def box30328_27_gram556_left : Option (Grid 12) := box30328_27_gram556_leftRows.map Grid.ofRows
private theorem box30328_27_gram556_left_eq : splitChild? row30328Orientation.signs box30328_27_gram556_run64 0 0 5 7 (-138108729979313) false = box30328_27_gram556_left := by decide +kernel

private def box30328_27_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram556_run64 0 0 5 7 (-138108729979313) true).map Grid.toRows)
private def box30328_27_gram556_right : Option (Grid 12) := box30328_27_gram556_rightRows.map Grid.ofRows
private theorem box30328_27_gram556_right_eq : splitChild? row30328Orientation.signs box30328_27_gram556_run64 0 0 5 7 (-138108729979313) true = box30328_27_gram556_right := by decide +kernel

private def box30328_27_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram556_left.bind (run row30328Orientation.signs 32 0x87657683876365327680637087608730763063b8b3a5867380738753805282a0b3105310321063b8a8b782b6a2b5a0b5b1a586738073b052805287b0a1b0b2a06370317087306520b31063b882b6a2b5a0b5b1a58673a8538253b3a26572a37231726072b0528052a1b0b2a082a06370327063b8a8b7b3a782b6b376a2b572b5a0b5b1a571a5b0a5ba75b275a17586738073a8538753a372a17260725370327072507150))).map Grid.toRows)
private def box30328_27_gram557_run0 : Option (Grid 12) := box30328_27_gram557_run0Rows.map Grid.ofRows
private theorem box30328_27_gram557_run0_eq : (box30328_27_gram556_left.bind (run row30328Orientation.signs 32 0x87657683876365327680637087608730763063b8b3a5867380738753805282a0b3105310321063b8a8b782b6a2b5a0b5b1a586738073b052805287b0a1b0b2a06370317087306520b31063b882b6a2b5a0b5b1a58673a8538253b3a26572a37231726072b0528052a1b0b2a082a06370327063b8a8b7b3a782b6b376a2b572b5a0b5b1a571a5b0a5ba75b275a17586738073a8538753a372a17260725370327072507150)) = box30328_27_gram557_run0 := by decide +kernel

private def box30328_27_gram557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram557_run0.bind (run row30328Orientation.signs 32 0x87657683876365327680637087608730763063b8b3a5867380738753805282a0b3105310321063b8a8b782b6a2b5a0b5b1a586738073b052805287b0a1b0b2a06370317087306520b31063b882b6a2b5a0b5b1a58673a8538253b3a26572a37231726072))).map Grid.toRows)
private def box30328_27_gram557_run32 : Option (Grid 12) := box30328_27_gram557_run32Rows.map Grid.ofRows
private theorem box30328_27_gram557_run32_eq : (box30328_27_gram557_run0.bind (run row30328Orientation.signs 32 0x87657683876365327680637087608730763063b8b3a5867380738753805282a0b3105310321063b8a8b782b6a2b5a0b5b1a586738073b052805287b0a1b0b2a06370317087306520b31063b882b6a2b5a0b5b1a58673a8538253b3a26572a37231726072)) = box30328_27_gram557_run32 := by decide +kernel

private def box30328_27_gram557_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram557_run32.bind (run row30328Orientation.signs 18 0x87657683876365327680637087608730763063b8b3a5867380738753805282a0b3105310))).map Grid.toRows)
private def box30328_27_gram557_run64 : Option (Grid 12) := box30328_27_gram557_run64Rows.map Grid.ofRows
private theorem box30328_27_gram557_run64_eq : (box30328_27_gram557_run32.bind (run row30328Orientation.signs 18 0x87657683876365327680637087608730763063b8b3a5867380738753805282a0b3105310)) = box30328_27_gram557_run64 := by decide +kernel

private theorem box30328_27_gram557_run : box30328_27_gram556_left.bind (run row30328Orientation.signs 82 0x87657683876365327680637087608730763063b8b3a5867380738753805282a0b3105310321063b8a8b782b6a2b5a0b5b1a586738073b052805287b0a1b0b2a06370317087306520b31063b882b6a2b5a0b5b1a58673a8538253b3a26572a37231726072b0528052a1b0b2a082a06370327063b8a8b7b3a782b6b376a2b572b5a0b5b1a571a5b0a5ba75b275a17586738073a8538753a372a17260725370327072507150) = box30328_27_gram557_run64 :=
  run_from_eq row30328Orientation.signs 32 50 0x87657683876365327680637087608730763063b8b3a5867380738753805282a0b3105310321063b8a8b782b6a2b5a0b5b1a586738073b052805287b0a1b0b2a06370317087306520b31063b882b6a2b5a0b5b1a58673a8538253b3a26572a37231726072b0528052a1b0b2a082a06370327063b8a8b7b3a782b6b376a2b572b5a0b5b1a571a5b0a5ba75b275a17586738073a8538753a372a17260725370327072507150 box30328_27_gram557_run0_eq (run_from_eq row30328Orientation.signs 32 18 0x87657683876365327680637087608730763063b8b3a5867380738753805282a0b3105310321063b8a8b782b6a2b5a0b5b1a586738073b052805287b0a1b0b2a06370317087306520b31063b882b6a2b5a0b5b1a58673a8538253b3a26572a37231726072 box30328_27_gram557_run32_eq (box30328_27_gram557_run64_eq))

def box30328_27_gram557 : Tree 12 := .close 82 0x87657683876365327680637087608730763063b8b3a5867380738753805282a0b3105310321063b8a8b782b6a2b5a0b5b1a586738073b052805287b0a1b0b2a06370317087306520b31063b882b6a2b5a0b5b1a58673a8538253b3a26572a37231726072b0528052a1b0b2a082a06370327063b8a8b7b3a782b6b376a2b572b5a0b5b1a571a5b0a5ba75b275a17586738073a8538753a372a17260725370327072507150
private theorem box30328_27_gram557_checked : box30328_27_gram557.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram556_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram557_run (by decide +kernel)

private def box30328_27_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram556_right.bind (run row30328Orientation.signs 32 0x8073805282a08730a8b782b6a2b58765b265867380738730652087656073652063b8b37686736073805287b0637063b882b6b37686736072805282a072a0637063b8a8b782b6b37686738073607287b063b865b7b3a7b376a2b572b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_27_gram558_run0 : Option (Grid 12) := box30328_27_gram558_run0Rows.map Grid.ofRows
private theorem box30328_27_gram558_run0_eq : (box30328_27_gram556_right.bind (run row30328Orientation.signs 32 0x8073805282a08730a8b782b6a2b58765b265867380738730652087656073652063b8b37686736073805287b0637063b882b6b37686736072805282a072a0637063b8a8b782b6b37686738073607287b063b865b7b3a7b376a2b572b5a0b5b0a5ba75)) = box30328_27_gram558_run0 := by decide +kernel

private def box30328_27_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram558_run0.bind (run row30328Orientation.signs 17 0x8073805282a08730a8b782b6a2b58765b265867380738730652087656073652063b8))).map Grid.toRows)
private def box30328_27_gram558_run32 : Option (Grid 12) := box30328_27_gram558_run32Rows.map Grid.ofRows
private theorem box30328_27_gram558_run32_eq : (box30328_27_gram558_run0.bind (run row30328Orientation.signs 17 0x8073805282a08730a8b782b6a2b58765b265867380738730652087656073652063b8)) = box30328_27_gram558_run32 := by decide +kernel

private theorem box30328_27_gram558_run : box30328_27_gram556_right.bind (run row30328Orientation.signs 49 0x8073805282a08730a8b782b6a2b58765b265867380738730652087656073652063b8b37686736073805287b0637063b882b6b37686736072805282a072a0637063b8a8b782b6b37686738073607287b063b865b7b3a7b376a2b572b5a0b5b0a5ba75) = box30328_27_gram558_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x8073805282a08730a8b782b6a2b58765b265867380738730652087656073652063b8b37686736073805287b0637063b882b6b37686736072805282a072a0637063b8a8b782b6b37686738073607287b063b865b7b3a7b376a2b572b5a0b5b0a5ba75 box30328_27_gram558_run0_eq (box30328_27_gram558_run32_eq)

def box30328_27_gram558 : Tree 12 := .close 49 0x8073805282a08730a8b782b6a2b58765b265867380738730652087656073652063b8b37686736073805287b0637063b882b6b37686736072805282a072a0637063b8a8b782b6b37686738073607287b063b865b7b3a7b376a2b572b5a0b5b0a5ba75
private theorem box30328_27_gram558_checked : box30328_27_gram558.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram556_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram558_run (by decide +kernel)

def box30328_27_gram556 : Tree 12 := .split 69 0x63b8b3768673637063b8b3768673607272a0637063b8b376a2b586736072b05287b0b2a072a0637063b8b376a2b5a0b586736072b05263b8b376b0a58673b2a072a063b8b376a2b5a0b58673637063b8b37686736072b05287b0b2a072a0637063a26072a2b572b571a5b0a5b2a072a0a2b5a0b56372b052b2a072a03270b3a7b0a772b5b0a5a0737250 5 7 (-138108729979313) box30328_27_gram557 box30328_27_gram558
private theorem box30328_27_gram556_checked : box30328_27_gram556.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram552_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram556_run box30328_27_gram556_left_eq box30328_27_gram556_right_eq box30328_27_gram557_checked box30328_27_gram558_checked

def box30328_27_gram552 : Tree 12 := .split 4 0xa0b5a152b2512150 0 7 (84708178831131) box30328_27_gram553 box30328_27_gram556
private theorem box30328_27_gram552_checked : box30328_27_gram552.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram551_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram552_run box30328_27_gram552_left_eq box30328_27_gram552_right_eq box30328_27_gram553_checked box30328_27_gram556_checked

private def box30328_27_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram551_right.bind (run row30328Orientation.signs 20 0x637272b5b2a0a2b5a0b5b052b2a0a2b5a0b5b0a5b052b2a03270b0a772b5a0b5b0a5b25172502150))).map Grid.toRows)
private def box30328_27_gram559_run0 : Option (Grid 12) := box30328_27_gram559_run0Rows.map Grid.ofRows
private theorem box30328_27_gram559_run0_eq : (box30328_27_gram551_right.bind (run row30328Orientation.signs 20 0x637272b5b2a0a2b5a0b5b052b2a0a2b5a0b5b0a5b052b2a03270b0a772b5a0b5b0a5b25172502150)) = box30328_27_gram559_run0 := by decide +kernel

private theorem box30328_27_gram559_run : box30328_27_gram551_right.bind (run row30328Orientation.signs 20 0x637272b5b2a0a2b5a0b5b052b2a0a2b5a0b5b0a5b052b2a03270b0a772b5a0b5b0a5b25172502150) = box30328_27_gram559_run0 :=
  box30328_27_gram559_run0_eq

private def box30328_27_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram559_run0 0 0 0 7 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram559_left : Option (Grid 12) := box30328_27_gram559_leftRows.map Grid.ofRows
private theorem box30328_27_gram559_left_eq : splitChild? row30328Orientation.signs box30328_27_gram559_run0 0 0 0 7 (84708178831131) false = box30328_27_gram559_left := by decide +kernel

private def box30328_27_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram559_run0 0 0 0 7 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram559_right : Option (Grid 12) := box30328_27_gram559_rightRows.map Grid.ofRows
private theorem box30328_27_gram559_right_eq : splitChild? row30328Orientation.signs box30328_27_gram559_run0 0 0 0 7 (84708178831131) true = box30328_27_gram559_right := by decide +kernel

private def box30328_27_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram559_left.bind (run row30328Orientation.signs 4 0x6370637260723270))).map Grid.toRows)
private def box30328_27_gram560_run0 : Option (Grid 12) := box30328_27_gram560_run0Rows.map Grid.ofRows
private theorem box30328_27_gram560_run0_eq : (box30328_27_gram559_left.bind (run row30328Orientation.signs 4 0x6370637260723270)) = box30328_27_gram560_run0 := by decide +kernel

private theorem box30328_27_gram560_run : box30328_27_gram559_left.bind (run row30328Orientation.signs 4 0x6370637260723270) = box30328_27_gram560_run0 :=
  box30328_27_gram560_run0_eq

private def box30328_27_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram560_run0 0 0 5 7 (-138108729979313) false).map Grid.toRows)
private def box30328_27_gram560_left : Option (Grid 12) := box30328_27_gram560_leftRows.map Grid.ofRows
private theorem box30328_27_gram560_left_eq : splitChild? row30328Orientation.signs box30328_27_gram560_run0 0 0 5 7 (-138108729979313) false = box30328_27_gram560_left := by decide +kernel

private def box30328_27_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram560_run0 0 0 5 7 (-138108729979313) true).map Grid.toRows)
private def box30328_27_gram560_right : Option (Grid 12) := box30328_27_gram560_rightRows.map Grid.ofRows
private theorem box30328_27_gram560_right_eq : splitChild? row30328Orientation.signs box30328_27_gram560_run0 0 0 5 7 (-138108729979313) true = box30328_27_gram560_right := by decide +kernel

private def box30328_27_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram560_left.bind (run row30328Orientation.signs 32 0x87637680637087608730763063b8b3a586738073875380a2a8326370b310531063b882b68673a3726072b052a05182a063703170312063b8a8b7b3a782b6a2b572b5b3a5b1a571a5b0a5ba75b275a17586738073a8538753a372a17260725370327072507150))).map Grid.toRows)
private def box30328_27_gram561_run0 : Option (Grid 12) := box30328_27_gram561_run0Rows.map Grid.ofRows
private theorem box30328_27_gram561_run0_eq : (box30328_27_gram560_left.bind (run row30328Orientation.signs 32 0x87637680637087608730763063b8b3a586738073875380a2a8326370b310531063b882b68673a3726072b052a05182a063703170312063b8a8b7b3a782b6a2b572b5b3a5b1a571a5b0a5ba75b275a17586738073a8538753a372a17260725370327072507150)) = box30328_27_gram561_run0 := by decide +kernel

private def box30328_27_gram561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram561_run0.bind (run row30328Orientation.signs 19 0x87637680637087608730763063b8b3a586738073875380a2a8326370b310531063b882b68673))).map Grid.toRows)
private def box30328_27_gram561_run32 : Option (Grid 12) := box30328_27_gram561_run32Rows.map Grid.ofRows
private theorem box30328_27_gram561_run32_eq : (box30328_27_gram561_run0.bind (run row30328Orientation.signs 19 0x87637680637087608730763063b8b3a586738073875380a2a8326370b310531063b882b68673)) = box30328_27_gram561_run32 := by decide +kernel

private theorem box30328_27_gram561_run : box30328_27_gram560_left.bind (run row30328Orientation.signs 51 0x87637680637087608730763063b8b3a586738073875380a2a8326370b310531063b882b68673a3726072b052a05182a063703170312063b8a8b7b3a782b6a2b572b5b3a5b1a571a5b0a5ba75b275a17586738073a8538753a372a17260725370327072507150) = box30328_27_gram561_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x87637680637087608730763063b8b3a586738073875380a2a8326370b310531063b882b68673a3726072b052a05182a063703170312063b8a8b7b3a782b6a2b572b5b3a5b1a571a5b0a5ba75b275a17586738073a8538753a372a17260725370327072507150 box30328_27_gram561_run0_eq (box30328_27_gram561_run32_eq)

def box30328_27_gram561 : Tree 12 := .close 51 0x87637680637087608730763063b8b3a586738073875380a2a8326370b310531063b882b68673a3726072b052a05182a063703170312063b8a8b7b3a782b6a2b572b5b3a5b1a571a5b0a5ba75b275a17586738073a8538753a372a17260725370327072507150
private theorem box30328_27_gram561_checked : box30328_27_gram561.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram560_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram561_run (by decide +kernel)

private def box30328_27_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram560_right.bind (run row30328Orientation.signs 32 0x63b882b692a6b376b1a586738765a672a1526370652063b8a8b7b376a2b587656072b2516370327065207210b1a571a56072a152712065b7b3a7a2b572b5ba7586738073a85387535370))).map Grid.toRows)
private def box30328_27_gram562_run0 : Option (Grid 12) := box30328_27_gram562_run0Rows.map Grid.ofRows
private theorem box30328_27_gram562_run0_eq : (box30328_27_gram560_right.bind (run row30328Orientation.signs 32 0x63b882b692a6b376b1a586738765a672a1526370652063b8a8b7b376a2b587656072b2516370327065207210b1a571a56072a152712065b7b3a7a2b572b5ba7586738073a85387535370)) = box30328_27_gram562_run0 := by decide +kernel

private def box30328_27_gram562_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram562_run0.bind (run row30328Orientation.signs 5 0x63b882b692a6b376b1a5))).map Grid.toRows)
private def box30328_27_gram562_run32 : Option (Grid 12) := box30328_27_gram562_run32Rows.map Grid.ofRows
private theorem box30328_27_gram562_run32_eq : (box30328_27_gram562_run0.bind (run row30328Orientation.signs 5 0x63b882b692a6b376b1a5)) = box30328_27_gram562_run32 := by decide +kernel

private theorem box30328_27_gram562_run : box30328_27_gram560_right.bind (run row30328Orientation.signs 37 0x63b882b692a6b376b1a586738765a672a1526370652063b8a8b7b376a2b587656072b2516370327065207210b1a571a56072a152712065b7b3a7a2b572b5ba7586738073a85387535370) = box30328_27_gram562_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x63b882b692a6b376b1a586738765a672a1526370652063b8a8b7b376a2b587656072b2516370327065207210b1a571a56072a152712065b7b3a7a2b572b5ba7586738073a85387535370 box30328_27_gram562_run0_eq (box30328_27_gram562_run32_eq)

private def box30328_27_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram562_run32 0 0 0 5 (203312176426280) false).map Grid.toRows)
private def box30328_27_gram562_left : Option (Grid 12) := box30328_27_gram562_leftRows.map Grid.ofRows
private theorem box30328_27_gram562_left_eq : splitChild? row30328Orientation.signs box30328_27_gram562_run32 0 0 0 5 (203312176426280) false = box30328_27_gram562_left := by decide +kernel

private def box30328_27_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram562_run32 0 0 0 5 (203312176426280) true).map Grid.toRows)
private def box30328_27_gram562_right : Option (Grid 12) := box30328_27_gram562_rightRows.map Grid.ofRows
private theorem box30328_27_gram562_right_eq : splitChild? row30328Orientation.signs box30328_27_gram562_run32 0 0 0 5 (203312176426280) true = box30328_27_gram562_right := by decide +kernel

private def box30328_27_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram562_left.bind (run row30328Orientation.signs 32 0x91849872917281728732984182a0873081303210a8b781b782b687658673807397a280a265729172a072a05182a06370317087307120721063b8a8b782b692a6b376a2b5876586738073a85397a280a2a672a37231726072a152b2517251a05182a0537021506520))).map Grid.toRows)
private def box30328_27_gram563_run0 : Option (Grid 12) := box30328_27_gram563_run0Rows.map Grid.ofRows
private theorem box30328_27_gram563_run0_eq : (box30328_27_gram562_left.bind (run row30328Orientation.signs 32 0x91849872917281728732984182a0873081303210a8b781b782b687658673807397a280a265729172a072a05182a06370317087307120721063b8a8b782b692a6b376a2b5876586738073a85397a280a2a672a37231726072a152b2517251a05182a0537021506520)) = box30328_27_gram563_run0 := by decide +kernel

private def box30328_27_gram563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram563_run0.bind (run row30328Orientation.signs 20 0x91849872917281728732984182a0873081303210a8b781b782b687658673807397a280a265729172))).map Grid.toRows)
private def box30328_27_gram563_run32 : Option (Grid 12) := box30328_27_gram563_run32Rows.map Grid.ofRows
private theorem box30328_27_gram563_run32_eq : (box30328_27_gram563_run0.bind (run row30328Orientation.signs 20 0x91849872917281728732984182a0873081303210a8b781b782b687658673807397a280a265729172)) = box30328_27_gram563_run32 := by decide +kernel

private theorem box30328_27_gram563_run : box30328_27_gram562_left.bind (run row30328Orientation.signs 52 0x91849872917281728732984182a0873081303210a8b781b782b687658673807397a280a265729172a072a05182a06370317087307120721063b8a8b782b692a6b376a2b5876586738073a85397a280a2a672a37231726072a152b2517251a05182a0537021506520) = box30328_27_gram563_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x91849872917281728732984182a0873081303210a8b781b782b687658673807397a280a265729172a072a05182a06370317087307120721063b8a8b782b692a6b376a2b5876586738073a85397a280a2a672a37231726072a152b2517251a05182a0537021506520 box30328_27_gram563_run0_eq (box30328_27_gram563_run32_eq)

def box30328_27_gram563 : Tree 12 := .close 52 0x91849872917281728732984182a0873081303210a8b781b782b687658673807397a280a265729172a072a05182a06370317087307120721063b8a8b782b692a6b376a2b5876586738073a85397a280a2a672a37231726072a152b2517251a05182a0537021506520
private theorem box30328_27_gram563_checked : box30328_27_gram563.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram562_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram563_run (by decide +kernel)

private def box30328_27_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram562_right.bind (run row30328Orientation.signs 32 0x70867685876586738073875380a26072a83287326532827087305310321063b882b6b3768673807380a231707120721063b8a8b782b6b376a0b5b3a587658673a372317282a053703270725021506520))).map Grid.toRows)
private def box30328_27_gram564_run0 : Option (Grid 12) := box30328_27_gram564_run0Rows.map Grid.ofRows
private theorem box30328_27_gram564_run0_eq : (box30328_27_gram562_right.bind (run row30328Orientation.signs 32 0x70867685876586738073875380a26072a83287326532827087305310321063b882b6b3768673807380a231707120721063b8a8b782b6b376a0b5b3a587658673a372317282a053703270725021506520)) = box30328_27_gram564_run0 := by decide +kernel

private def box30328_27_gram564_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram564_run0.bind (run row30328Orientation.signs 8 0x70867685876586738073875380a26072))).map Grid.toRows)
private def box30328_27_gram564_run32 : Option (Grid 12) := box30328_27_gram564_run32Rows.map Grid.ofRows
private theorem box30328_27_gram564_run32_eq : (box30328_27_gram564_run0.bind (run row30328Orientation.signs 8 0x70867685876586738073875380a26072)) = box30328_27_gram564_run32 := by decide +kernel

private theorem box30328_27_gram564_run : box30328_27_gram562_right.bind (run row30328Orientation.signs 40 0x70867685876586738073875380a26072a83287326532827087305310321063b882b6b3768673807380a231707120721063b8a8b782b6b376a0b5b3a587658673a372317282a053703270725021506520) = box30328_27_gram564_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x70867685876586738073875380a26072a83287326532827087305310321063b882b6b3768673807380a231707120721063b8a8b782b6b376a0b5b3a587658673a372317282a053703270725021506520 box30328_27_gram564_run0_eq (box30328_27_gram564_run32_eq)

def box30328_27_gram564 : Tree 12 := .close 40 0x70867685876586738073875380a26072a83287326532827087305310321063b882b6b3768673807380a231707120721063b8a8b782b6b376a0b5b3a587658673a372317282a053703270725021506520
private theorem box30328_27_gram564_checked : box30328_27_gram564.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram562_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram564_run (by decide +kernel)

def box30328_27_gram562 : Tree 12 := .split 37 0x63b882b692a6b376b1a586738765a672a1526370652063b8a8b7b376a2b587656072b2516370327065207210b1a571a56072a152712065b7b3a7a2b572b5ba7586738073a85387535370 0 5 (203312176426280) box30328_27_gram563 box30328_27_gram564
private theorem box30328_27_gram562_checked : box30328_27_gram562.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram560_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram562_run box30328_27_gram562_left_eq box30328_27_gram562_right_eq box30328_27_gram563_checked box30328_27_gram564_checked

def box30328_27_gram560 : Tree 12 := .split 4 0x6370637260723270 5 7 (-138108729979313) box30328_27_gram561 box30328_27_gram562
private theorem box30328_27_gram560_checked : box30328_27_gram560.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram559_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram560_run box30328_27_gram560_left_eq box30328_27_gram560_right_eq box30328_27_gram561_checked box30328_27_gram562_checked

private def box30328_27_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram559_right.bind (run row30328Orientation.signs 32 0x76808760873080736073805282a0876063b8a8b782b6a2b5b3a586738073a853875380a2b2a082a0b310531063b882b6b376a2b5a0b5b3a5b1a5a372a172b2a08670637031703120a8b7a2b571a5b0a5b275b075a0738073a8538753a17260725370327072507150))).map Grid.toRows)
private def box30328_27_gram565_run0 : Option (Grid 12) := box30328_27_gram565_run0Rows.map Grid.ofRows
private theorem box30328_27_gram565_run0_eq : (box30328_27_gram559_right.bind (run row30328Orientation.signs 32 0x76808760873080736073805282a0876063b8a8b782b6a2b5b3a586738073a853875380a2b2a082a0b310531063b882b6b376a2b5a0b5b3a5b1a5a372a172b2a08670637031703120a8b7a2b571a5b0a5b275b075a0738073a8538753a17260725370327072507150)) = box30328_27_gram565_run0 := by decide +kernel

private def box30328_27_gram565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram565_run0.bind (run row30328Orientation.signs 20 0x76808760873080736073805282a0876063b8a8b782b6a2b5b3a586738073a853875380a2b2a082a0))).map Grid.toRows)
private def box30328_27_gram565_run32 : Option (Grid 12) := box30328_27_gram565_run32Rows.map Grid.ofRows
private theorem box30328_27_gram565_run32_eq : (box30328_27_gram565_run0.bind (run row30328Orientation.signs 20 0x76808760873080736073805282a0876063b8a8b782b6a2b5b3a586738073a853875380a2b2a082a0)) = box30328_27_gram565_run32 := by decide +kernel

private theorem box30328_27_gram565_run : box30328_27_gram559_right.bind (run row30328Orientation.signs 52 0x76808760873080736073805282a0876063b8a8b782b6a2b5b3a586738073a853875380a2b2a082a0b310531063b882b6b376a2b5a0b5b3a5b1a5a372a172b2a08670637031703120a8b7a2b571a5b0a5b275b075a0738073a8538753a17260725370327072507150) = box30328_27_gram565_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x76808760873080736073805282a0876063b8a8b782b6a2b5b3a586738073a853875380a2b2a082a0b310531063b882b6b376a2b5a0b5b3a5b1a5a372a172b2a08670637031703120a8b7a2b571a5b0a5b275b075a0738073a8538753a17260725370327072507150 box30328_27_gram565_run0_eq (box30328_27_gram565_run32_eq)

def box30328_27_gram565 : Tree 12 := .close 52 0x76808760873080736073805282a0876063b8a8b782b6a2b5b3a586738073a853875380a2b2a082a0b310531063b882b6b376a2b5a0b5b3a5b1a5a372a172b2a08670637031703120a8b7a2b571a5b0a5b275b075a0738073a8538753a17260725370327072507150
private theorem box30328_27_gram565_checked : box30328_27_gram565.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram559_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram565_run (by decide +kernel)

def box30328_27_gram559 : Tree 12 := .split 20 0x637272b5b2a0a2b5a0b5b052b2a0a2b5a0b5b0a5b052b2a03270b0a772b5a0b5b0a5b25172502150 0 7 (84708178831131) box30328_27_gram560 box30328_27_gram565
private theorem box30328_27_gram559_checked : box30328_27_gram559.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram551_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram559_run box30328_27_gram559_left_eq box30328_27_gram559_right_eq box30328_27_gram560_checked box30328_27_gram565_checked

def box30328_27_gram551 : Tree 12 := .split 2 0xba75b075 0 5 (197664367016987) box30328_27_gram552 box30328_27_gram559
theorem box30328_27_gram551_checked : box30328_27_gram551.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram541_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram551_run box30328_27_gram551_left_eq box30328_27_gram551_right_eq box30328_27_gram552_checked box30328_27_gram559_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
