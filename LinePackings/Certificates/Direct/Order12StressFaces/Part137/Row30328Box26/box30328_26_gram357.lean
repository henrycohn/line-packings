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
private def box30328_26_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram343_right.bind (run row30328Orientation.signs 6 0x72b5a0b5b05265a7b3a7ba75))).map Grid.toRows)
private def box30328_26_gram357_run0 : Option (Grid 12) := box30328_26_gram357_run0Rows.map Grid.ofRows
private theorem box30328_26_gram357_run0_eq : (box30328_26_gram343_right.bind (run row30328Orientation.signs 6 0x72b5a0b5b05265a7b3a7ba75)) = box30328_26_gram357_run0 := by decide +kernel

private theorem box30328_26_gram357_run : box30328_26_gram343_right.bind (run row30328Orientation.signs 6 0x72b5a0b5b05265a7b3a7ba75) = box30328_26_gram357_run0 :=
  box30328_26_gram357_run0_eq

private def box30328_26_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram357_run0 0 0 0 7 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram357_left : Option (Grid 12) := box30328_26_gram357_leftRows.map Grid.ofRows
private theorem box30328_26_gram357_left_eq : splitChild? row30328Orientation.signs box30328_26_gram357_run0 0 0 0 7 (106910469005980) false = box30328_26_gram357_left := by decide +kernel

private def box30328_26_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram357_run0 0 0 0 7 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram357_right : Option (Grid 12) := box30328_26_gram357_rightRows.map Grid.ofRows
private theorem box30328_26_gram357_right_eq : splitChild? row30328Orientation.signs box30328_26_gram357_run0 0 0 0 7 (106910469005980) true = box30328_26_gram357_right := by decide +kernel

private def box30328_26_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram357_left.bind (run row30328Orientation.signs 5 0xb2a6a6726372327072a0))).map Grid.toRows)
private def box30328_26_gram358_run0 : Option (Grid 12) := box30328_26_gram358_run0Rows.map Grid.ofRows
private theorem box30328_26_gram358_run0_eq : (box30328_26_gram357_left.bind (run row30328Orientation.signs 5 0xb2a6a6726372327072a0)) = box30328_26_gram358_run0 := by decide +kernel

private theorem box30328_26_gram358_run : box30328_26_gram357_left.bind (run row30328Orientation.signs 5 0xb2a6a6726372327072a0) = box30328_26_gram358_run0 :=
  box30328_26_gram358_run0_eq

private def box30328_26_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram358_run0 0 0 0 5 (152183712950925) false).map Grid.toRows)
private def box30328_26_gram358_left : Option (Grid 12) := box30328_26_gram358_leftRows.map Grid.ofRows
private theorem box30328_26_gram358_left_eq : splitChild? row30328Orientation.signs box30328_26_gram358_run0 0 0 0 5 (152183712950925) false = box30328_26_gram358_left := by decide +kernel

private def box30328_26_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram358_run0 0 0 0 5 (152183712950925) true).map Grid.toRows)
private def box30328_26_gram358_right : Option (Grid 12) := box30328_26_gram358_rightRows.map Grid.ofRows
private theorem box30328_26_gram358_right_eq : splitChild? row30328Orientation.signs box30328_26_gram358_run0 0 0 0 5 (152183712950925) true = box30328_26_gram358_right := by decide +kernel

private def box30328_26_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram358_left.bind (run row30328Orientation.signs 8 0x52707250721071a5a120a0b7b0522150))).map Grid.toRows)
private def box30328_26_gram359_run0 : Option (Grid 12) := box30328_26_gram359_run0Rows.map Grid.ofRows
private theorem box30328_26_gram359_run0_eq : (box30328_26_gram358_left.bind (run row30328Orientation.signs 8 0x52707250721071a5a120a0b7b0522150)) = box30328_26_gram359_run0 := by decide +kernel

private theorem box30328_26_gram359_run : box30328_26_gram358_left.bind (run row30328Orientation.signs 8 0x52707250721071a5a120a0b7b0522150) = box30328_26_gram359_run0 :=
  box30328_26_gram359_run0_eq

def box30328_26_gram359 : Tree 12 := .close 8 0x52707250721071a5a120a0b7b0522150
private theorem box30328_26_gram359_checked : box30328_26_gram359.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram358_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram359_run (by decide +kernel)

private def box30328_26_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram358_right.bind (run row30328Orientation.signs 8 0xb052b2a6a67272b5b2a6a67272b52150))).map Grid.toRows)
private def box30328_26_gram360_run0 : Option (Grid 12) := box30328_26_gram360_run0Rows.map Grid.ofRows
private theorem box30328_26_gram360_run0_eq : (box30328_26_gram358_right.bind (run row30328Orientation.signs 8 0xb052b2a6a67272b5b2a6a67272b52150)) = box30328_26_gram360_run0 := by decide +kernel

private theorem box30328_26_gram360_run : box30328_26_gram358_right.bind (run row30328Orientation.signs 8 0xb052b2a6a67272b5b2a6a67272b52150) = box30328_26_gram360_run0 :=
  box30328_26_gram360_run0_eq

private def box30328_26_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram360_run0 0 0 5 7 (-137457583737521) false).map Grid.toRows)
private def box30328_26_gram360_left : Option (Grid 12) := box30328_26_gram360_leftRows.map Grid.ofRows
private theorem box30328_26_gram360_left_eq : splitChild? row30328Orientation.signs box30328_26_gram360_run0 0 0 5 7 (-137457583737521) false = box30328_26_gram360_left := by decide +kernel

private def box30328_26_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram360_run0 0 0 5 7 (-137457583737521) true).map Grid.toRows)
private def box30328_26_gram360_right : Option (Grid 12) := box30328_26_gram360_rightRows.map Grid.ofRows
private theorem box30328_26_gram360_right_eq : splitChild? row30328Orientation.signs box30328_26_gram360_run0 0 0 5 7 (-137457583737521) true = box30328_26_gram360_right := by decide +kernel

private def box30328_26_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram360_left.bind (run row30328Orientation.signs 32 0x632060b832a8a8b7a3b7b38780b6b386b0868276a2b5768563858675b27587658073607387638732653272a0b370637087305310321063b882b680b6a2b586758765807365726072b05287b0b3a0b2a072a0a37031707120a0b7b0a7a2b572b571a53172b052a051a1b0b2a0327071207210a0b7b3a7b0a772b571a5b052a051a1b0b2a0b0a7a0b5ba75))).map Grid.toRows)
private def box30328_26_gram361_run0 : Option (Grid 12) := box30328_26_gram361_run0Rows.map Grid.ofRows
private theorem box30328_26_gram361_run0_eq : (box30328_26_gram360_left.bind (run row30328Orientation.signs 32 0x632060b832a8a8b7a3b7b38780b6b386b0868276a2b5768563858675b27587658073607387638732653272a0b370637087305310321063b882b680b6a2b586758765807365726072b05287b0b3a0b2a072a0a37031707120a0b7b0a7a2b572b571a53172b052a051a1b0b2a0327071207210a0b7b3a7b0a772b571a5b052a051a1b0b2a0b0a7a0b5ba75)) = box30328_26_gram361_run0 := by decide +kernel

private def box30328_26_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram361_run0.bind (run row30328Orientation.signs 32 0x632060b832a8a8b7a3b7b38780b6b386b0868276a2b5768563858675b27587658073607387638732653272a0b370637087305310321063b882b680b6a2b586758765807365726072b052))).map Grid.toRows)
private def box30328_26_gram361_run32 : Option (Grid 12) := box30328_26_gram361_run32Rows.map Grid.ofRows
private theorem box30328_26_gram361_run32_eq : (box30328_26_gram361_run0.bind (run row30328Orientation.signs 32 0x632060b832a8a8b7a3b7b38780b6b386b0868276a2b5768563858675b27587658073607387638732653272a0b370637087305310321063b882b680b6a2b586758765807365726072b052)) = box30328_26_gram361_run32 := by decide +kernel

private def box30328_26_gram361_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram361_run32.bind (run row30328Orientation.signs 5 0x632060b832a8a8b7a3b7))).map Grid.toRows)
private def box30328_26_gram361_run64 : Option (Grid 12) := box30328_26_gram361_run64Rows.map Grid.ofRows
private theorem box30328_26_gram361_run64_eq : (box30328_26_gram361_run32.bind (run row30328Orientation.signs 5 0x632060b832a8a8b7a3b7)) = box30328_26_gram361_run64 := by decide +kernel

private theorem box30328_26_gram361_run : box30328_26_gram360_left.bind (run row30328Orientation.signs 69 0x632060b832a8a8b7a3b7b38780b6b386b0868276a2b5768563858675b27587658073607387638732653272a0b370637087305310321063b882b680b6a2b586758765807365726072b05287b0b3a0b2a072a0a37031707120a0b7b0a7a2b572b571a53172b052a051a1b0b2a0327071207210a0b7b3a7b0a772b571a5b052a051a1b0b2a0b0a7a0b5ba75) = box30328_26_gram361_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x632060b832a8a8b7a3b7b38780b6b386b0868276a2b5768563858675b27587658073607387638732653272a0b370637087305310321063b882b680b6a2b586758765807365726072b05287b0b3a0b2a072a0a37031707120a0b7b0a7a2b572b571a53172b052a051a1b0b2a0327071207210a0b7b3a7b0a772b571a5b052a051a1b0b2a0b0a7a0b5ba75 box30328_26_gram361_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x632060b832a8a8b7a3b7b38780b6b386b0868276a2b5768563858675b27587658073607387638732653272a0b370637087305310321063b882b680b6a2b586758765807365726072b052 box30328_26_gram361_run32_eq (box30328_26_gram361_run64_eq))

def box30328_26_gram361 : Tree 12 := .close 69 0x632060b832a8a8b7a3b7b38780b6b386b0868276a2b5768563858675b27587658073607387638732653272a0b370637087305310321063b882b680b6a2b586758765807365726072b05287b0b3a0b2a072a0a37031707120a0b7b0a7a2b572b571a53172b052a051a1b0b2a0327071207210a0b7b3a7b0a772b571a5b052a051a1b0b2a0b0a7a0b5ba75
private theorem box30328_26_gram361_checked : box30328_26_gram361.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram360_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram361_run (by decide +kernel)

private def box30328_26_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram360_right.bind (run row30328Orientation.signs 14 0x7150712050b7b0a772b571a5b075b052a051a120b210a0b7b0a7ba75))).map Grid.toRows)
private def box30328_26_gram362_run0 : Option (Grid 12) := box30328_26_gram362_run0Rows.map Grid.ofRows
private theorem box30328_26_gram362_run0_eq : (box30328_26_gram360_right.bind (run row30328Orientation.signs 14 0x7150712050b7b0a772b571a5b075b052a051a120b210a0b7b0a7ba75)) = box30328_26_gram362_run0 := by decide +kernel

private theorem box30328_26_gram362_run : box30328_26_gram360_right.bind (run row30328Orientation.signs 14 0x7150712050b7b0a772b571a5b075b052a051a120b210a0b7b0a7ba75) = box30328_26_gram362_run0 :=
  box30328_26_gram362_run0_eq

def box30328_26_gram362 : Tree 12 := .close 14 0x7150712050b7b0a772b571a5b075b052a051a120b210a0b7b0a7ba75
private theorem box30328_26_gram362_checked : box30328_26_gram362.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram360_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram362_run (by decide +kernel)

def box30328_26_gram360 : Tree 12 := .split 8 0xb052b2a6a67272b5b2a6a67272b52150 5 7 (-137457583737521) box30328_26_gram361 box30328_26_gram362
private theorem box30328_26_gram360_checked : box30328_26_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram358_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram360_run box30328_26_gram360_left_eq box30328_26_gram360_right_eq box30328_26_gram361_checked box30328_26_gram362_checked

def box30328_26_gram358 : Tree 12 := .split 5 0xb2a6a6726372327072a0 0 5 (152183712950925) box30328_26_gram359 box30328_26_gram360
private theorem box30328_26_gram358_checked : box30328_26_gram358.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram357_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram358_run box30328_26_gram358_left_eq box30328_26_gram358_right_eq box30328_26_gram359_checked box30328_26_gram360_checked

private def box30328_26_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram357_right.bind (run row30328Orientation.signs 8 0xb0a7b2a6a073a672637272a032707230))).map Grid.toRows)
private def box30328_26_gram363_run0 : Option (Grid 12) := box30328_26_gram363_run0Rows.map Grid.ofRows
private theorem box30328_26_gram363_run0_eq : (box30328_26_gram357_right.bind (run row30328Orientation.signs 8 0xb0a7b2a6a073a672637272a032707230)) = box30328_26_gram363_run0 := by decide +kernel

private theorem box30328_26_gram363_run : box30328_26_gram357_right.bind (run row30328Orientation.signs 8 0xb0a7b2a6a073a672637272a032707230) = box30328_26_gram363_run0 :=
  box30328_26_gram363_run0_eq

private def box30328_26_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram363_run0 0 0 0 5 (152183712950925) false).map Grid.toRows)
private def box30328_26_gram363_left : Option (Grid 12) := box30328_26_gram363_leftRows.map Grid.ofRows
private theorem box30328_26_gram363_left_eq : splitChild? row30328Orientation.signs box30328_26_gram363_run0 0 0 0 5 (152183712950925) false = box30328_26_gram363_left := by decide +kernel

private def box30328_26_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram363_run0 0 0 0 5 (152183712950925) true).map Grid.toRows)
private def box30328_26_gram363_right : Option (Grid 12) := box30328_26_gram363_rightRows.map Grid.ofRows
private theorem box30328_26_gram363_right_eq : splitChild? row30328Orientation.signs box30328_26_gram363_run0 0 0 0 5 (152183712950925) true = box30328_26_gram363_right := by decide +kernel

private def box30328_26_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram363_left.bind (run row30328Orientation.signs 32 0x76535382653263b882b68653825363728230b3105310321063b880736572b3a072a03170a2b5b1a571a58675b27587656572a3723172b052b271a051a1b071b072a032a0a370a0b7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b7b0a7b052a051b2a0a0b7a172b052b2a072a0a0b771a5a172b05272a071203120b210a0b7b0522150))).map Grid.toRows)
private def box30328_26_gram364_run0 : Option (Grid 12) := box30328_26_gram364_run0Rows.map Grid.ofRows
private theorem box30328_26_gram364_run0_eq : (box30328_26_gram363_left.bind (run row30328Orientation.signs 32 0x76535382653263b882b68653825363728230b3105310321063b880736572b3a072a03170a2b5b1a571a58675b27587656572a3723172b052b271a051a1b071b072a032a0a370a0b7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b7b0a7b052a051b2a0a0b7a172b052b2a072a0a0b771a5a172b05272a071203120b210a0b7b0522150)) = box30328_26_gram364_run0 := by decide +kernel

private def box30328_26_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram364_run0.bind (run row30328Orientation.signs 32 0x76535382653263b882b68653825363728230b3105310321063b880736572b3a072a03170a2b5b1a571a58675b27587656572a3723172b052b271a051a1b071b072a032a0a370a0b7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7))).map Grid.toRows)
private def box30328_26_gram364_run32 : Option (Grid 12) := box30328_26_gram364_run32Rows.map Grid.ofRows
private theorem box30328_26_gram364_run32_eq : (box30328_26_gram364_run0.bind (run row30328Orientation.signs 32 0x76535382653263b882b68653825363728230b3105310321063b880736572b3a072a03170a2b5b1a571a58675b27587656572a3723172b052b271a051a1b071b072a032a0a370a0b7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7)) = box30328_26_gram364_run32 := by decide +kernel

private def box30328_26_gram364_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram364_run32.bind (run row30328Orientation.signs 14 0x76535382653263b882b68653825363728230b3105310321063b88073))).map Grid.toRows)
private def box30328_26_gram364_run64 : Option (Grid 12) := box30328_26_gram364_run64Rows.map Grid.ofRows
private theorem box30328_26_gram364_run64_eq : (box30328_26_gram364_run32.bind (run row30328Orientation.signs 14 0x76535382653263b882b68653825363728230b3105310321063b88073)) = box30328_26_gram364_run64 := by decide +kernel

private theorem box30328_26_gram364_run : box30328_26_gram363_left.bind (run row30328Orientation.signs 78 0x76535382653263b882b68653825363728230b3105310321063b880736572b3a072a03170a2b5b1a571a58675b27587656572a3723172b052b271a051a1b071b072a032a0a370a0b7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b7b0a7b052a051b2a0a0b7a172b052b2a072a0a0b771a5a172b05272a071203120b210a0b7b0522150) = box30328_26_gram364_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x76535382653263b882b68653825363728230b3105310321063b880736572b3a072a03170a2b5b1a571a58675b27587656572a3723172b052b271a051a1b071b072a032a0a370a0b7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b7b0a7b052a051b2a0a0b7a172b052b2a072a0a0b771a5a172b05272a071203120b210a0b7b0522150 box30328_26_gram364_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x76535382653263b882b68653825363728230b3105310321063b880736572b3a072a03170a2b5b1a571a58675b27587656572a3723172b052b271a051a1b071b072a032a0a370a0b7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7 box30328_26_gram364_run32_eq (box30328_26_gram364_run64_eq))

def box30328_26_gram364 : Tree 12 := .close 78 0x76535382653263b882b68653825363728230b3105310321063b880736572b3a072a03170a2b5b1a571a58675b27587656572a3723172b052b271a051a1b071b072a032a0a370a0b7b0a7a2b572b5b1a571a5b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b7b0a7b052a051a1b0b2a0a0b7b0a7b052a051b2a0a0b7a172b052b2a072a0a0b771a5a172b05272a071203120b210a0b7b0522150
private theorem box30328_26_gram364_checked : box30328_26_gram364.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram363_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram364_run (by decide +kernel)

private def box30328_26_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram363_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_26_gram365_run0 : Option (Grid 12) := box30328_26_gram365_run0Rows.map Grid.ofRows
private theorem box30328_26_gram365_run0_eq : (box30328_26_gram363_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_26_gram365_run0 := by decide +kernel

private theorem box30328_26_gram365_run : box30328_26_gram363_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_26_gram365_run0 :=
  box30328_26_gram365_run0_eq

private def box30328_26_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram365_run0 0 0 5 7 (-137457583737521) false).map Grid.toRows)
private def box30328_26_gram365_left : Option (Grid 12) := box30328_26_gram365_leftRows.map Grid.ofRows
private theorem box30328_26_gram365_left_eq : splitChild? row30328Orientation.signs box30328_26_gram365_run0 0 0 5 7 (-137457583737521) false = box30328_26_gram365_left := by decide +kernel

private def box30328_26_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram365_run0 0 0 5 7 (-137457583737521) true).map Grid.toRows)
private def box30328_26_gram365_right : Option (Grid 12) := box30328_26_gram365_rightRows.map Grid.ofRows
private theorem box30328_26_gram365_right_eq : splitChild? row30328Orientation.signs box30328_26_gram365_run0 0 0 5 7 (-137457583737521) true = box30328_26_gram365_right := by decide +kernel

private def box30328_26_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram365_left.bind (run row30328Orientation.signs 32 0x76535382652063b882b66073865382536532b3a063b8867382738753a3726370b3105310321063b83170b310b1a571a58675a17563a26572a37231726072b052a6b0a1b071b072a032707120a2b572b5a0b571a5b2756072b052a1b0b2a072a0b3a7a0b5b0a5ba75b052))).map Grid.toRows)
private def box30328_26_gram366_run0 : Option (Grid 12) := box30328_26_gram366_run0Rows.map Grid.ofRows
private theorem box30328_26_gram366_run0_eq : (box30328_26_gram365_left.bind (run row30328Orientation.signs 32 0x76535382652063b882b66073865382536532b3a063b8867382738753a3726370b3105310321063b83170b310b1a571a58675a17563a26572a37231726072b052a6b0a1b071b072a032707120a2b572b5a0b571a5b2756072b052a1b0b2a072a0b3a7a0b5b0a5ba75b052)) = box30328_26_gram366_run0 := by decide +kernel

private def box30328_26_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram366_run0.bind (run row30328Orientation.signs 21 0x76535382652063b882b66073865382536532b3a063b8867382738753a3726370b3105310321063b83170))).map Grid.toRows)
private def box30328_26_gram366_run32 : Option (Grid 12) := box30328_26_gram366_run32Rows.map Grid.ofRows
private theorem box30328_26_gram366_run32_eq : (box30328_26_gram366_run0.bind (run row30328Orientation.signs 21 0x76535382652063b882b66073865382536532b3a063b8867382738753a3726370b3105310321063b83170)) = box30328_26_gram366_run32 := by decide +kernel

private theorem box30328_26_gram366_run : box30328_26_gram365_left.bind (run row30328Orientation.signs 53 0x76535382652063b882b66073865382536532b3a063b8867382738753a3726370b3105310321063b83170b310b1a571a58675a17563a26572a37231726072b052a6b0a1b071b072a032707120a2b572b5a0b571a5b2756072b052a1b0b2a072a0b3a7a0b5b0a5ba75b052) = box30328_26_gram366_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x76535382652063b882b66073865382536532b3a063b8867382738753a3726370b3105310321063b83170b310b1a571a58675a17563a26572a37231726072b052a6b0a1b071b072a032707120a2b572b5a0b571a5b2756072b052a1b0b2a072a0b3a7a0b5b0a5ba75b052 box30328_26_gram366_run0_eq (box30328_26_gram366_run32_eq)

def box30328_26_gram366 : Tree 12 := .close 53 0x76535382652063b882b66073865382536532b3a063b8867382738753a3726370b3105310321063b83170b310b1a571a58675a17563a26572a37231726072b052a6b0a1b071b072a032707120a2b572b5a0b571a5b2756072b052a1b0b2a072a0b3a7a0b5b0a5ba75b052
private theorem box30328_26_gram366_checked : box30328_26_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram365_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram366_run (by decide +kernel)

private def box30328_26_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram365_right.bind (run row30328Orientation.signs 32 0x763063b88675653232a0b3708730b310531063b853b7b0a7b1a58675a1756572a37231726072b0528052a05171b0b3a082a072a032a0a3708230a1207120a0b782b6a2b572b5b1a571a58675b27580736572b052a1b0b2a072a0327065b7b3a7b0a7a8b587b5a0b5ba75b052))).map Grid.toRows)
private def box30328_26_gram367_run0 : Option (Grid 12) := box30328_26_gram367_run0Rows.map Grid.ofRows
private theorem box30328_26_gram367_run0_eq : (box30328_26_gram365_right.bind (run row30328Orientation.signs 32 0x763063b88675653232a0b3708730b310531063b853b7b0a7b1a58675a1756572a37231726072b0528052a05171b0b3a082a072a032a0a3708230a1207120a0b782b6a2b572b5b1a571a58675b27580736572b052a1b0b2a072a0327065b7b3a7b0a7a8b587b5a0b5ba75b052)) = box30328_26_gram367_run0 := by decide +kernel

private def box30328_26_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram367_run0.bind (run row30328Orientation.signs 22 0x763063b88675653232a0b3708730b310531063b853b7b0a7b1a58675a1756572a37231726072b0528052a051))).map Grid.toRows)
private def box30328_26_gram367_run32 : Option (Grid 12) := box30328_26_gram367_run32Rows.map Grid.ofRows
private theorem box30328_26_gram367_run32_eq : (box30328_26_gram367_run0.bind (run row30328Orientation.signs 22 0x763063b88675653232a0b3708730b310531063b853b7b0a7b1a58675a1756572a37231726072b0528052a051)) = box30328_26_gram367_run32 := by decide +kernel

private theorem box30328_26_gram367_run : box30328_26_gram365_right.bind (run row30328Orientation.signs 54 0x763063b88675653232a0b3708730b310531063b853b7b0a7b1a58675a1756572a37231726072b0528052a05171b0b3a082a072a032a0a3708230a1207120a0b782b6a2b572b5b1a571a58675b27580736572b052a1b0b2a072a0327065b7b3a7b0a7a8b587b5a0b5ba75b052) = box30328_26_gram367_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x763063b88675653232a0b3708730b310531063b853b7b0a7b1a58675a1756572a37231726072b0528052a05171b0b3a082a072a032a0a3708230a1207120a0b782b6a2b572b5b1a571a58675b27580736572b052a1b0b2a072a0327065b7b3a7b0a7a8b587b5a0b5ba75b052 box30328_26_gram367_run0_eq (box30328_26_gram367_run32_eq)

def box30328_26_gram367 : Tree 12 := .close 54 0x763063b88675653232a0b3708730b310531063b853b7b0a7b1a58675a1756572a37231726072b0528052a05171b0b3a082a072a032a0a3708230a1207120a0b782b6a2b572b5b1a571a58675b27580736572b052a1b0b2a072a0327065b7b3a7b0a7a8b587b5a0b5ba75b052
private theorem box30328_26_gram367_checked : box30328_26_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram365_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram367_run (by decide +kernel)

def box30328_26_gram365 : Tree 12 := .split 1 0x2150 5 7 (-137457583737521) box30328_26_gram366 box30328_26_gram367
private theorem box30328_26_gram365_checked : box30328_26_gram365.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram363_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram365_run box30328_26_gram365_left_eq box30328_26_gram365_right_eq box30328_26_gram366_checked box30328_26_gram367_checked

def box30328_26_gram363 : Tree 12 := .split 8 0xb0a7b2a6a073a672637272a032707230 0 5 (152183712950925) box30328_26_gram364 box30328_26_gram365
private theorem box30328_26_gram363_checked : box30328_26_gram363.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram357_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram363_run box30328_26_gram363_left_eq box30328_26_gram363_right_eq box30328_26_gram364_checked box30328_26_gram365_checked

def box30328_26_gram357 : Tree 12 := .split 6 0x72b5a0b5b05265a7b3a7ba75 0 7 (106910469005980) box30328_26_gram358 box30328_26_gram363
theorem box30328_26_gram357_checked : box30328_26_gram357.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram343_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram357_run box30328_26_gram357_left_eq box30328_26_gram357_right_eq box30328_26_gram358_checked box30328_26_gram363_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
