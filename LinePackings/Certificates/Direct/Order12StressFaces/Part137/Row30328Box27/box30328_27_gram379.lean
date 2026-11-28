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
private def box30328_27_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram365_right.bind (run row30328Orientation.signs 3 0x65a7b2a5ba75))).map Grid.toRows)
private def box30328_27_gram379_run0 : Option (Grid 12) := box30328_27_gram379_run0Rows.map Grid.ofRows
private theorem box30328_27_gram379_run0_eq : (box30328_27_gram365_right.bind (run row30328Orientation.signs 3 0x65a7b2a5ba75)) = box30328_27_gram379_run0 := by decide +kernel

private theorem box30328_27_gram379_run : box30328_27_gram365_right.bind (run row30328Orientation.signs 3 0x65a7b2a5ba75) = box30328_27_gram379_run0 :=
  box30328_27_gram379_run0_eq

private def box30328_27_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram379_run0 0 0 0 5 (152481891742644) false).map Grid.toRows)
private def box30328_27_gram379_left : Option (Grid 12) := box30328_27_gram379_leftRows.map Grid.ofRows
private theorem box30328_27_gram379_left_eq : splitChild? row30328Orientation.signs box30328_27_gram379_run0 0 0 0 5 (152481891742644) false = box30328_27_gram379_left := by decide +kernel

private def box30328_27_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram379_run0 0 0 0 5 (152481891742644) true).map Grid.toRows)
private def box30328_27_gram379_right : Option (Grid 12) := box30328_27_gram379_rightRows.map Grid.ofRows
private theorem box30328_27_gram379_right_eq : splitChild? row30328Orientation.signs box30328_27_gram379_run0 0 0 0 5 (152481891742644) true = box30328_27_gram379_right := by decide +kernel

private def box30328_27_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram379_left.bind (run row30328Orientation.signs 10 0xb2a6a67272b5b2a6a67272a072b5a0b5b0522150))).map Grid.toRows)
private def box30328_27_gram380_run0 : Option (Grid 12) := box30328_27_gram380_run0Rows.map Grid.ofRows
private theorem box30328_27_gram380_run0_eq : (box30328_27_gram379_left.bind (run row30328Orientation.signs 10 0xb2a6a67272b5b2a6a67272a072b5a0b5b0522150)) = box30328_27_gram380_run0 := by decide +kernel

private theorem box30328_27_gram380_run : box30328_27_gram379_left.bind (run row30328Orientation.signs 10 0xb2a6a67272b5b2a6a67272a072b5a0b5b0522150) = box30328_27_gram380_run0 :=
  box30328_27_gram380_run0_eq

private def box30328_27_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram380_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram380_left : Option (Grid 12) := box30328_27_gram380_leftRows.map Grid.ofRows
private theorem box30328_27_gram380_left_eq : splitChild? row30328Orientation.signs box30328_27_gram380_run0 0 0 0 7 (107299416468302) false = box30328_27_gram380_left := by decide +kernel

private def box30328_27_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram380_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram380_right : Option (Grid 12) := box30328_27_gram380_rightRows.map Grid.ofRows
private theorem box30328_27_gram380_right_eq : splitChild? row30328Orientation.signs box30328_27_gram380_run0 0 0 0 7 (107299416468302) true = box30328_27_gram380_right := by decide +kernel

private def box30328_27_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram380_left.bind (run row30328Orientation.signs 32 0x87508730852082b680b6807386538253657263725372607253a072a032a0a3708230531063b8a0b7a2b572b58675b2758765807365723172b05287b0b3a072a032a0a370b210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052))).map Grid.toRows)
private def box30328_27_gram381_run0 : Option (Grid 12) := box30328_27_gram381_run0Rows.map Grid.ofRows
private theorem box30328_27_gram381_run0_eq : (box30328_27_gram380_left.bind (run row30328Orientation.signs 32 0x87508730852082b680b6807386538253657263725372607253a072a032a0a3708230531063b8a0b7a2b572b58675b2758765807365723172b05287b0b3a072a032a0a370b210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052)) = box30328_27_gram381_run0 := by decide +kernel

private def box30328_27_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram381_run0.bind (run row30328Orientation.signs 14 0x87508730852082b680b6807386538253657263725372607253a072a0))).map Grid.toRows)
private def box30328_27_gram381_run32 : Option (Grid 12) := box30328_27_gram381_run32Rows.map Grid.ofRows
private theorem box30328_27_gram381_run32_eq : (box30328_27_gram381_run0.bind (run row30328Orientation.signs 14 0x87508730852082b680b6807386538253657263725372607253a072a0)) = box30328_27_gram381_run32 := by decide +kernel

private theorem box30328_27_gram381_run : box30328_27_gram380_left.bind (run row30328Orientation.signs 46 0x87508730852082b680b6807386538253657263725372607253a072a032a0a3708230531063b8a0b7a2b572b58675b2758765807365723172b05287b0b3a072a032a0a370b210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052) = box30328_27_gram381_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x87508730852082b680b6807386538253657263725372607253a072a032a0a3708230531063b8a0b7a2b572b58675b2758765807365723172b05287b0b3a072a032a0a370b210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052 box30328_27_gram381_run0_eq (box30328_27_gram381_run32_eq)

def box30328_27_gram381 : Tree 12 := .close 46 0x87508730852082b680b6807386538253657263725372607253a072a032a0a3708230531063b8a0b7a2b572b58675b2758765807365723172b05287b0b3a072a032a0a370b210a0b7b0a772b571a5b052a051a120b210a0b7b0a7b052
private theorem box30328_27_gram381_checked : box30328_27_gram381.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram380_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram381_run (by decide +kernel)

private def box30328_27_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram380_right.bind (run row30328Orientation.signs 32 0xa0b771a5a172b052b27172a0a0b771a5a172b052b27172a0a0b771a5a172b052b27172a0a0b771a5a172b05272a0a0b7b2a671a5a672a172b05272a071203120b210a0b7b0a7a073b0527230))).map Grid.toRows)
private def box30328_27_gram382_run0 : Option (Grid 12) := box30328_27_gram382_run0Rows.map Grid.ofRows
private theorem box30328_27_gram382_run0_eq : (box30328_27_gram380_right.bind (run row30328Orientation.signs 32 0xa0b771a5a172b052b27172a0a0b771a5a172b052b27172a0a0b771a5a172b052b27172a0a0b771a5a172b05272a0a0b7b2a671a5a672a172b05272a071203120b210a0b7b0a7a073b0527230)) = box30328_27_gram382_run0 := by decide +kernel

private def box30328_27_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram382_run0.bind (run row30328Orientation.signs 6 0xa0b771a5a172b052b27172a0))).map Grid.toRows)
private def box30328_27_gram382_run32 : Option (Grid 12) := box30328_27_gram382_run32Rows.map Grid.ofRows
private theorem box30328_27_gram382_run32_eq : (box30328_27_gram382_run0.bind (run row30328Orientation.signs 6 0xa0b771a5a172b052b27172a0)) = box30328_27_gram382_run32 := by decide +kernel

private theorem box30328_27_gram382_run : box30328_27_gram380_right.bind (run row30328Orientation.signs 38 0xa0b771a5a172b052b27172a0a0b771a5a172b052b27172a0a0b771a5a172b052b27172a0a0b771a5a172b05272a0a0b7b2a671a5a672a172b05272a071203120b210a0b7b0a7a073b0527230) = box30328_27_gram382_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0xa0b771a5a172b052b27172a0a0b771a5a172b052b27172a0a0b771a5a172b052b27172a0a0b771a5a172b05272a0a0b7b2a671a5a672a172b05272a071203120b210a0b7b0a7a073b0527230 box30328_27_gram382_run0_eq (box30328_27_gram382_run32_eq)

private def box30328_27_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram382_run32 0 0 5 7 (-138108729979313) false).map Grid.toRows)
private def box30328_27_gram382_left : Option (Grid 12) := box30328_27_gram382_leftRows.map Grid.ofRows
private theorem box30328_27_gram382_left_eq : splitChild? row30328Orientation.signs box30328_27_gram382_run32 0 0 5 7 (-138108729979313) false = box30328_27_gram382_left := by decide +kernel

private def box30328_27_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram382_run32 0 0 5 7 (-138108729979313) true).map Grid.toRows)
private def box30328_27_gram382_right : Option (Grid 12) := box30328_27_gram382_rightRows.map Grid.ofRows
private theorem box30328_27_gram382_right_eq : splitChild? row30328Orientation.signs box30328_27_gram382_run32 0 0 5 7 (-138108729979313) true = box30328_27_gram382_right := by decide +kernel

private def box30328_27_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram382_left.bind (run row30328Orientation.signs 32 0x76535382653263b853b782b6865382536572637282a072a032a0b3708230b3105310321063b8a8b7a3b753b731b7a0b7a2b572b5b1a571a58675b275a17580736572b052a051a8b087b0a1b071b0b3a0b2a072a0a370a0b7b0a7a2b5b1a58073b052a051a1b0b2a0a0b7b3a7b0a787b5ba75b052b27172a0))).map Grid.toRows)
private def box30328_27_gram383_run0 : Option (Grid 12) := box30328_27_gram383_run0Rows.map Grid.ofRows
private theorem box30328_27_gram383_run0_eq : (box30328_27_gram382_left.bind (run row30328Orientation.signs 32 0x76535382653263b853b782b6865382536572637282a072a032a0b3708230b3105310321063b8a8b7a3b753b731b7a0b7a2b572b5b1a571a58675b275a17580736572b052a051a8b087b0a1b071b0b3a0b2a072a0a370a0b7b0a7a2b5b1a58073b052a051a1b0b2a0a0b7b3a7b0a787b5ba75b052b27172a0)) = box30328_27_gram383_run0 := by decide +kernel

private def box30328_27_gram383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram383_run0.bind (run row30328Orientation.signs 28 0x76535382653263b853b782b6865382536572637282a072a032a0b3708230b3105310321063b8a8b7a3b753b731b7a0b7a2b572b5b1a571a5))).map Grid.toRows)
private def box30328_27_gram383_run32 : Option (Grid 12) := box30328_27_gram383_run32Rows.map Grid.ofRows
private theorem box30328_27_gram383_run32_eq : (box30328_27_gram383_run0.bind (run row30328Orientation.signs 28 0x76535382653263b853b782b6865382536572637282a072a032a0b3708230b3105310321063b8a8b7a3b753b731b7a0b7a2b572b5b1a571a5)) = box30328_27_gram383_run32 := by decide +kernel

private theorem box30328_27_gram383_run : box30328_27_gram382_left.bind (run row30328Orientation.signs 60 0x76535382653263b853b782b6865382536572637282a072a032a0b3708230b3105310321063b8a8b7a3b753b731b7a0b7a2b572b5b1a571a58675b275a17580736572b052a051a8b087b0a1b071b0b3a0b2a072a0a370a0b7b0a7a2b5b1a58073b052a051a1b0b2a0a0b7b3a7b0a787b5ba75b052b27172a0) = box30328_27_gram383_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x76535382653263b853b782b6865382536572637282a072a032a0b3708230b3105310321063b8a8b7a3b753b731b7a0b7a2b572b5b1a571a58675b275a17580736572b052a051a8b087b0a1b071b0b3a0b2a072a0a370a0b7b0a7a2b5b1a58073b052a051a1b0b2a0a0b7b3a7b0a787b5ba75b052b27172a0 box30328_27_gram383_run0_eq (box30328_27_gram383_run32_eq)

def box30328_27_gram383 : Tree 12 := .close 60 0x76535382653263b853b782b6865382536572637282a072a032a0b3708230b3105310321063b8a8b7a3b753b731b7a0b7a2b572b5b1a571a58675b275a17580736572b052a051a8b087b0a1b071b0b3a0b2a072a0a370a0b7b0a7a2b5b1a58073b052a051a1b0b2a0a0b7b3a7b0a787b5ba75b052b27172a0
private theorem box30328_27_gram383_checked : box30328_27_gram383.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram382_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram383_run (by decide +kernel)

private def box30328_27_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram382_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051a120b210a0b7b0a7ba75))).map Grid.toRows)
private def box30328_27_gram384_run0 : Option (Grid 12) := box30328_27_gram384_run0Rows.map Grid.ofRows
private theorem box30328_27_gram384_run0_eq : (box30328_27_gram382_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051a120b210a0b7b0a7ba75)) = box30328_27_gram384_run0 := by decide +kernel

private theorem box30328_27_gram384_run : box30328_27_gram382_right.bind (run row30328Orientation.signs 9 0xb0a7b075b052a051a120b210a0b7b0a7ba75) = box30328_27_gram384_run0 :=
  box30328_27_gram384_run0_eq

def box30328_27_gram384 : Tree 12 := .close 9 0xb0a7b075b052a051a120b210a0b7b0a7ba75
private theorem box30328_27_gram384_checked : box30328_27_gram384.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram382_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram384_run (by decide +kernel)

def box30328_27_gram382 : Tree 12 := .split 38 0xa0b771a5a172b052b27172a0a0b771a5a172b052b27172a0a0b771a5a172b052b27172a0a0b771a5a172b05272a0a0b7b2a671a5a672a172b05272a071203120b210a0b7b0a7a073b0527230 5 7 (-138108729979313) box30328_27_gram383 box30328_27_gram384
private theorem box30328_27_gram382_checked : box30328_27_gram382.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram380_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram382_run box30328_27_gram382_left_eq box30328_27_gram382_right_eq box30328_27_gram383_checked box30328_27_gram384_checked

def box30328_27_gram380 : Tree 12 := .split 10 0xb2a6a67272b5b2a6a67272a072b5a0b5b0522150 0 7 (107299416468302) box30328_27_gram381 box30328_27_gram382
private theorem box30328_27_gram380_checked : box30328_27_gram380.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram379_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram380_run box30328_27_gram380_left_eq box30328_27_gram380_right_eq box30328_27_gram381_checked box30328_27_gram382_checked

private def box30328_27_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram379_right.bind (run row30328Orientation.signs 3 0x72a0a0b52150))).map Grid.toRows)
private def box30328_27_gram385_run0 : Option (Grid 12) := box30328_27_gram385_run0Rows.map Grid.ofRows
private theorem box30328_27_gram385_run0_eq : (box30328_27_gram379_right.bind (run row30328Orientation.signs 3 0x72a0a0b52150)) = box30328_27_gram385_run0 := by decide +kernel

private theorem box30328_27_gram385_run : box30328_27_gram379_right.bind (run row30328Orientation.signs 3 0x72a0a0b52150) = box30328_27_gram385_run0 :=
  box30328_27_gram385_run0_eq

private def box30328_27_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram385_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram385_left : Option (Grid 12) := box30328_27_gram385_leftRows.map Grid.ofRows
private theorem box30328_27_gram385_left_eq : splitChild? row30328Orientation.signs box30328_27_gram385_run0 0 0 0 7 (107299416468302) false = box30328_27_gram385_left := by decide +kernel

private def box30328_27_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram385_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram385_right : Option (Grid 12) := box30328_27_gram385_rightRows.map Grid.ofRows
private theorem box30328_27_gram385_right_eq : splitChild? row30328Orientation.signs box30328_27_gram385_run0 0 0 0 7 (107299416468302) true = box30328_27_gram385_right := by decide +kernel

private def box30328_27_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram385_left.bind (run row30328Orientation.signs 13 0xb052b2a6a67272b5b2a6a67272b5b2a6a6726372327072b572a0))).map Grid.toRows)
private def box30328_27_gram386_run0 : Option (Grid 12) := box30328_27_gram386_run0Rows.map Grid.ofRows
private theorem box30328_27_gram386_run0_eq : (box30328_27_gram385_left.bind (run row30328Orientation.signs 13 0xb052b2a6a67272b5b2a6a67272b5b2a6a6726372327072b572a0)) = box30328_27_gram386_run0 := by decide +kernel

private theorem box30328_27_gram386_run : box30328_27_gram385_left.bind (run row30328Orientation.signs 13 0xb052b2a6a67272b5b2a6a67272b5b2a6a6726372327072b572a0) = box30328_27_gram386_run0 :=
  box30328_27_gram386_run0_eq

private def box30328_27_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram386_run0 0 0 5 7 (-138108729979313) false).map Grid.toRows)
private def box30328_27_gram386_left : Option (Grid 12) := box30328_27_gram386_leftRows.map Grid.ofRows
private theorem box30328_27_gram386_left_eq : splitChild? row30328Orientation.signs box30328_27_gram386_run0 0 0 5 7 (-138108729979313) false = box30328_27_gram386_left := by decide +kernel

private def box30328_27_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram386_run0 0 0 5 7 (-138108729979313) true).map Grid.toRows)
private def box30328_27_gram386_right : Option (Grid 12) := box30328_27_gram386_rightRows.map Grid.ofRows
private theorem box30328_27_gram386_right_eq : splitChild? row30328Orientation.signs box30328_27_gram386_run0 0 0 5 7 (-138108729979313) true = box30328_27_gram386_right := by decide +kernel

private def box30328_27_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram386_left.bind (run row30328Orientation.signs 32 0x768087608730763063b860b880b68673807360736072b05272a0b370637063b88675b275876563a26572a072a6b0b3a072a032a0a370a0b7b3a7b0a7a2b572b5b2756072b052a051a1b0b2a07210a0b7b0a772b571a5b052a051a1b0b2a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_27_gram387_run0 : Option (Grid 12) := box30328_27_gram387_run0Rows.map Grid.ofRows
private theorem box30328_27_gram387_run0_eq : (box30328_27_gram386_left.bind (run row30328Orientation.signs 32 0x768087608730763063b860b880b68673807360736072b05272a0b370637063b88675b275876563a26572a072a6b0b3a072a032a0a370a0b7b3a7b0a7a2b572b5b2756072b052a051a1b0b2a07210a0b7b0a772b571a5b052a051a1b0b2a0a0b5b0a5ba75)) = box30328_27_gram387_run0 := by decide +kernel

private def box30328_27_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram387_run0.bind (run row30328Orientation.signs 18 0x768087608730763063b860b880b68673807360736072b05272a0b370637063b88675b275))).map Grid.toRows)
private def box30328_27_gram387_run32 : Option (Grid 12) := box30328_27_gram387_run32Rows.map Grid.ofRows
private theorem box30328_27_gram387_run32_eq : (box30328_27_gram387_run0.bind (run row30328Orientation.signs 18 0x768087608730763063b860b880b68673807360736072b05272a0b370637063b88675b275)) = box30328_27_gram387_run32 := by decide +kernel

private theorem box30328_27_gram387_run : box30328_27_gram386_left.bind (run row30328Orientation.signs 50 0x768087608730763063b860b880b68673807360736072b05272a0b370637063b88675b275876563a26572a072a6b0b3a072a032a0a370a0b7b3a7b0a7a2b572b5b2756072b052a051a1b0b2a07210a0b7b0a772b571a5b052a051a1b0b2a0a0b5b0a5ba75) = box30328_27_gram387_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x768087608730763063b860b880b68673807360736072b05272a0b370637063b88675b275876563a26572a072a6b0b3a072a032a0a370a0b7b3a7b0a7a2b572b5b2756072b052a051a1b0b2a07210a0b7b0a772b571a5b052a051a1b0b2a0a0b5b0a5ba75 box30328_27_gram387_run0_eq (box30328_27_gram387_run32_eq)

def box30328_27_gram387 : Tree 12 := .close 50 0x768087608730763063b860b880b68673807360736072b05272a0b370637063b88675b275876563a26572a072a6b0b3a072a032a0a370a0b7b3a7b0a7a2b572b5b2756072b052a051a1b0b2a07210a0b7b0a772b571a5b052a051a1b0b2a0a0b5b0a5ba75
private theorem box30328_27_gram387_checked : box30328_27_gram387.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram386_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram387_run (by decide +kernel)

private def box30328_27_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram386_right.bind (run row30328Orientation.signs 16 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b0a0b7b0a7b2a6ba75))).map Grid.toRows)
private def box30328_27_gram388_run0 : Option (Grid 12) := box30328_27_gram388_run0Rows.map Grid.ofRows
private theorem box30328_27_gram388_run0_eq : (box30328_27_gram386_right.bind (run row30328Orientation.signs 16 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b0a0b7b0a7b2a6ba75)) = box30328_27_gram388_run0 := by decide +kernel

private theorem box30328_27_gram388_run : box30328_27_gram386_right.bind (run row30328Orientation.signs 16 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b0a0b7b0a7b2a6ba75) = box30328_27_gram388_run0 :=
  box30328_27_gram388_run0_eq

def box30328_27_gram388 : Tree 12 := .close 16 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a1b0a0b7b0a7b2a6ba75
private theorem box30328_27_gram388_checked : box30328_27_gram388.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram386_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram388_run (by decide +kernel)

def box30328_27_gram386 : Tree 12 := .split 13 0xb052b2a6a67272b5b2a6a67272b5b2a6a6726372327072b572a0 5 7 (-138108729979313) box30328_27_gram387 box30328_27_gram388
private theorem box30328_27_gram386_checked : box30328_27_gram386.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram385_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram386_run box30328_27_gram386_left_eq box30328_27_gram386_right_eq box30328_27_gram387_checked box30328_27_gram388_checked

private def box30328_27_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram385_right.bind (run row30328Orientation.signs 7 0x72a0b2a6a073a672637232707230))).map Grid.toRows)
private def box30328_27_gram389_run0 : Option (Grid 12) := box30328_27_gram389_run0Rows.map Grid.ofRows
private theorem box30328_27_gram389_run0_eq : (box30328_27_gram385_right.bind (run row30328Orientation.signs 7 0x72a0b2a6a073a672637232707230)) = box30328_27_gram389_run0 := by decide +kernel

private theorem box30328_27_gram389_run : box30328_27_gram385_right.bind (run row30328Orientation.signs 7 0x72a0b2a6a073a672637232707230) = box30328_27_gram389_run0 :=
  box30328_27_gram389_run0_eq

private def box30328_27_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram389_run0 0 0 5 7 (-138108729979313) false).map Grid.toRows)
private def box30328_27_gram389_left : Option (Grid 12) := box30328_27_gram389_leftRows.map Grid.ofRows
private theorem box30328_27_gram389_left_eq : splitChild? row30328Orientation.signs box30328_27_gram389_run0 0 0 5 7 (-138108729979313) false = box30328_27_gram389_left := by decide +kernel

private def box30328_27_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram389_run0 0 0 5 7 (-138108729979313) true).map Grid.toRows)
private def box30328_27_gram389_right : Option (Grid 12) := box30328_27_gram389_rightRows.map Grid.ofRows
private theorem box30328_27_gram389_right_eq : splitChild? row30328Orientation.signs box30328_27_gram389_run0 0 0 5 7 (-138108729979313) true = box30328_27_gram389_right := by decide +kernel

private def box30328_27_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram389_left.bind (run row30328Orientation.signs 32 0x8073805282b68765865382536572653263b88673827387536370b3105310321063b83170b310b1a571a5867531726072a1b071b072a032707120a2b572b5a0b5b1a571a5b052a1b0b2a072a0b3a7a0b5b0a5ba75b052))).map Grid.toRows)
private def box30328_27_gram390_run0 : Option (Grid 12) := box30328_27_gram390_run0Rows.map Grid.ofRows
private theorem box30328_27_gram390_run0_eq : (box30328_27_gram389_left.bind (run row30328Orientation.signs 32 0x8073805282b68765865382536572653263b88673827387536370b3105310321063b83170b310b1a571a5867531726072a1b071b072a032707120a2b572b5a0b5b1a571a5b052a1b0b2a072a0b3a7a0b5b0a5ba75b052)) = box30328_27_gram390_run0 := by decide +kernel

private def box30328_27_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram390_run0.bind (run row30328Orientation.signs 11 0x8073805282b68765865382536572653263b886738273))).map Grid.toRows)
private def box30328_27_gram390_run32 : Option (Grid 12) := box30328_27_gram390_run32Rows.map Grid.ofRows
private theorem box30328_27_gram390_run32_eq : (box30328_27_gram390_run0.bind (run row30328Orientation.signs 11 0x8073805282b68765865382536572653263b886738273)) = box30328_27_gram390_run32 := by decide +kernel

private theorem box30328_27_gram390_run : box30328_27_gram389_left.bind (run row30328Orientation.signs 43 0x8073805282b68765865382536572653263b88673827387536370b3105310321063b83170b310b1a571a5867531726072a1b071b072a032707120a2b572b5a0b5b1a571a5b052a1b0b2a072a0b3a7a0b5b0a5ba75b052) = box30328_27_gram390_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x8073805282b68765865382536572653263b88673827387536370b3105310321063b83170b310b1a571a5867531726072a1b071b072a032707120a2b572b5a0b5b1a571a5b052a1b0b2a072a0b3a7a0b5b0a5ba75b052 box30328_27_gram390_run0_eq (box30328_27_gram390_run32_eq)

def box30328_27_gram390 : Tree 12 := .close 43 0x8073805282b68765865382536572653263b88673827387536370b3105310321063b83170b310b1a571a5867531726072a1b071b072a032707120a2b572b5a0b5b1a571a5b052a1b0b2a072a0b3a7a0b5b0a5ba75b052
private theorem box30328_27_gram390_checked : box30328_27_gram390.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram389_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram390_run (by decide +kernel)

private def box30328_27_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram389_right.bind (run row30328Orientation.signs 32 0x76535382653282505310321063b882b680b680736073865363703170b310531063b853a7b1a571a58675a17587656572a37231726072b05271b0b3a072a03270a120a0b7a2b572b571a5b275a372b052a1b0b2a072a032707120b3a7b0a7a0b5ba75b052))).map Grid.toRows)
private def box30328_27_gram391_run0 : Option (Grid 12) := box30328_27_gram391_run0Rows.map Grid.ofRows
private theorem box30328_27_gram391_run0_eq : (box30328_27_gram389_right.bind (run row30328Orientation.signs 32 0x76535382653282505310321063b882b680b680736073865363703170b310531063b853a7b1a571a58675a17587656572a37231726072b05271b0b3a072a03270a120a0b7a2b572b571a5b275a372b052a1b0b2a072a032707120b3a7b0a7a0b5ba75b052)) = box30328_27_gram391_run0 := by decide +kernel

private def box30328_27_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram391_run0.bind (run row30328Orientation.signs 18 0x76535382653282505310321063b882b680b680736073865363703170b310531063b853a7))).map Grid.toRows)
private def box30328_27_gram391_run32 : Option (Grid 12) := box30328_27_gram391_run32Rows.map Grid.ofRows
private theorem box30328_27_gram391_run32_eq : (box30328_27_gram391_run0.bind (run row30328Orientation.signs 18 0x76535382653282505310321063b882b680b680736073865363703170b310531063b853a7)) = box30328_27_gram391_run32 := by decide +kernel

private theorem box30328_27_gram391_run : box30328_27_gram389_right.bind (run row30328Orientation.signs 50 0x76535382653282505310321063b882b680b680736073865363703170b310531063b853a7b1a571a58675a17587656572a37231726072b05271b0b3a072a03270a120a0b7a2b572b571a5b275a372b052a1b0b2a072a032707120b3a7b0a7a0b5ba75b052) = box30328_27_gram391_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x76535382653282505310321063b882b680b680736073865363703170b310531063b853a7b1a571a58675a17587656572a37231726072b05271b0b3a072a03270a120a0b7a2b572b571a5b275a372b052a1b0b2a072a032707120b3a7b0a7a0b5ba75b052 box30328_27_gram391_run0_eq (box30328_27_gram391_run32_eq)

def box30328_27_gram391 : Tree 12 := .close 50 0x76535382653282505310321063b882b680b680736073865363703170b310531063b853a7b1a571a58675a17587656572a37231726072b05271b0b3a072a03270a120a0b7a2b572b571a5b275a372b052a1b0b2a072a032707120b3a7b0a7a0b5ba75b052
private theorem box30328_27_gram391_checked : box30328_27_gram391.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram389_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram391_run (by decide +kernel)

def box30328_27_gram389 : Tree 12 := .split 7 0x72a0b2a6a073a672637232707230 5 7 (-138108729979313) box30328_27_gram390 box30328_27_gram391
private theorem box30328_27_gram389_checked : box30328_27_gram389.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram385_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram389_run box30328_27_gram389_left_eq box30328_27_gram389_right_eq box30328_27_gram390_checked box30328_27_gram391_checked

def box30328_27_gram385 : Tree 12 := .split 3 0x72a0a0b52150 0 7 (107299416468302) box30328_27_gram386 box30328_27_gram389
private theorem box30328_27_gram385_checked : box30328_27_gram385.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram379_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram385_run box30328_27_gram385_left_eq box30328_27_gram385_right_eq box30328_27_gram386_checked box30328_27_gram389_checked

def box30328_27_gram379 : Tree 12 := .split 3 0x65a7b2a5ba75 0 5 (152481891742644) box30328_27_gram380 box30328_27_gram385
theorem box30328_27_gram379_checked : box30328_27_gram379.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram365_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram379_run box30328_27_gram379_left_eq box30328_27_gram379_right_eq box30328_27_gram380_checked box30328_27_gram385_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
