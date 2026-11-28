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
private theorem box30328_23_gram541_run : box30328_23_gram521_right.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram521_right :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram521_right

private def box30328_23_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram521_right 0 0 0 7 (139903880076989) false).map Grid.toRows)
private def box30328_23_gram541_left : Option (Grid 12) := box30328_23_gram541_leftRows.map Grid.ofRows
private theorem box30328_23_gram541_left_eq : splitChild? row30328Orientation.signs box30328_23_gram521_right 0 0 0 7 (139903880076989) false = box30328_23_gram541_left := by decide +kernel

private def box30328_23_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram521_right 0 0 0 7 (139903880076989) true).map Grid.toRows)
private def box30328_23_gram541_right : Option (Grid 12) := box30328_23_gram541_rightRows.map Grid.ofRows
private theorem box30328_23_gram541_right_eq : splitChild? row30328Orientation.signs box30328_23_gram521_right 0 0 0 7 (139903880076989) true = box30328_23_gram541_right := by decide +kernel

private def box30328_23_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram541_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_23_gram542_run0 : Option (Grid 12) := box30328_23_gram542_run0Rows.map Grid.ofRows
private theorem box30328_23_gram542_run0_eq : (box30328_23_gram541_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_23_gram542_run0 := by decide +kernel

private theorem box30328_23_gram542_run : box30328_23_gram541_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_23_gram542_run0 :=
  box30328_23_gram542_run0_eq

private def box30328_23_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram542_run0 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram542_left : Option (Grid 12) := box30328_23_gram542_leftRows.map Grid.ofRows
private theorem box30328_23_gram542_left_eq : splitChild? row30328Orientation.signs box30328_23_gram542_run0 0 0 5 7 (-145926923221783) false = box30328_23_gram542_left := by decide +kernel

private def box30328_23_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram542_run0 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram542_right : Option (Grid 12) := box30328_23_gram542_rightRows.map Grid.ofRows
private theorem box30328_23_gram542_right_eq : splitChild? row30328Orientation.signs box30328_23_gram542_run0 0 0 5 7 (-145926923221783) true = box30328_23_gram542_right := by decide +kernel

private def box30328_23_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram542_left.bind (run row30328Orientation.signs 10 0xb052b2a0a0b5b052b2a0a0b5b2a5b0a5ba75b075))).map Grid.toRows)
private def box30328_23_gram543_run0 : Option (Grid 12) := box30328_23_gram543_run0Rows.map Grid.ofRows
private theorem box30328_23_gram543_run0_eq : (box30328_23_gram542_left.bind (run row30328Orientation.signs 10 0xb052b2a0a0b5b052b2a0a0b5b2a5b0a5ba75b075)) = box30328_23_gram543_run0 := by decide +kernel

private theorem box30328_23_gram543_run : box30328_23_gram542_left.bind (run row30328Orientation.signs 10 0xb052b2a0a0b5b052b2a0a0b5b2a5b0a5ba75b075) = box30328_23_gram543_run0 :=
  box30328_23_gram543_run0_eq

private def box30328_23_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram543_run0 0 0 0 5 (151290085734442) false).map Grid.toRows)
private def box30328_23_gram543_left : Option (Grid 12) := box30328_23_gram543_leftRows.map Grid.ofRows
private theorem box30328_23_gram543_left_eq : splitChild? row30328Orientation.signs box30328_23_gram543_run0 0 0 0 5 (151290085734442) false = box30328_23_gram543_left := by decide +kernel

private def box30328_23_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram543_run0 0 0 0 5 (151290085734442) true).map Grid.toRows)
private def box30328_23_gram543_right : Option (Grid 12) := box30328_23_gram543_rightRows.map Grid.ofRows
private theorem box30328_23_gram543_right_eq : splitChild? row30328Orientation.signs box30328_23_gram543_run0 0 0 0 5 (151290085734442) true = box30328_23_gram543_right := by decide +kernel

private def box30328_23_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram543_left.bind (run row30328Orientation.signs 29 0x53b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a0b571a5a372b052a1b0b2a072a032a03120a0b5a372b052b2a072a02150))).map Grid.toRows)
private def box30328_23_gram544_run0 : Option (Grid 12) := box30328_23_gram544_run0Rows.map Grid.ofRows
private theorem box30328_23_gram544_run0_eq : (box30328_23_gram543_left.bind (run row30328Orientation.signs 29 0x53b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a0b571a5a372b052a1b0b2a072a032a03120a0b5a372b052b2a072a02150)) = box30328_23_gram544_run0 := by decide +kernel

private theorem box30328_23_gram544_run : box30328_23_gram543_left.bind (run row30328Orientation.signs 29 0x53b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a0b571a5a372b052a1b0b2a072a032a03120a0b5a372b052b2a072a02150) = box30328_23_gram544_run0 :=
  box30328_23_gram544_run0_eq

private def box30328_23_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram544_run0 0 0 0 7 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram544_left : Option (Grid 12) := box30328_23_gram544_leftRows.map Grid.ofRows
private theorem box30328_23_gram544_left_eq : splitChild? row30328Orientation.signs box30328_23_gram544_run0 0 0 0 7 (128517674419536) false = box30328_23_gram544_left := by decide +kernel

private def box30328_23_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram544_run0 0 0 0 7 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram544_right : Option (Grid 12) := box30328_23_gram544_rightRows.map Grid.ofRows
private theorem box30328_23_gram544_right_eq : splitChild? row30328Orientation.signs box30328_23_gram544_run0 0 0 0 7 (128517674419536) true = box30328_23_gram544_right := by decide +kernel

private def box30328_23_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram544_left.bind (run row30328Orientation.signs 32 0x65206587607360528732873063b882b680b6658386a0a853a8b0a8b780738753a37263705310321053b7b0736052b3a031707130a6726572a372317272a032a07120))).map Grid.toRows)
private def box30328_23_gram545_run0 : Option (Grid 12) := box30328_23_gram545_run0Rows.map Grid.ofRows
private theorem box30328_23_gram545_run0_eq : (box30328_23_gram544_left.bind (run row30328Orientation.signs 32 0x65206587607360528732873063b882b680b6658386a0a853a8b0a8b780738753a37263705310321053b7b0736052b3a031707130a6726572a372317272a032a07120)) = box30328_23_gram545_run0 := by decide +kernel

private def box30328_23_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram545_run0.bind (run row30328Orientation.signs 1 0x6520))).map Grid.toRows)
private def box30328_23_gram545_run32 : Option (Grid 12) := box30328_23_gram545_run32Rows.map Grid.ofRows
private theorem box30328_23_gram545_run32_eq : (box30328_23_gram545_run0.bind (run row30328Orientation.signs 1 0x6520)) = box30328_23_gram545_run32 := by decide +kernel

private theorem box30328_23_gram545_run : box30328_23_gram544_left.bind (run row30328Orientation.signs 33 0x65206587607360528732873063b882b680b6658386a0a853a8b0a8b780738753a37263705310321053b7b0736052b3a031707130a6726572a372317272a032a07120) = box30328_23_gram545_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x65206587607360528732873063b882b680b6658386a0a853a8b0a8b780738753a37263705310321053b7b0736052b3a031707130a6726572a372317272a032a07120 box30328_23_gram545_run0_eq (box30328_23_gram545_run32_eq)

def box30328_23_gram545 : Tree 12 := .close 33 0x65206587607360528732873063b882b680b6658386a0a853a8b0a8b780738753a37263705310321053b7b0736052b3a031707130a6726572a372317272a032a07120
private theorem box30328_23_gram545_checked : box30328_23_gram545.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram544_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram545_run (by decide +kernel)

private def box30328_23_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram544_right.bind (run row30328Orientation.signs 29 0xb0868073607387b086b086a063b880b680736372b052605287b086a0b3a0b2a0a8b7b2a7b0a5a0738073a8538753a67265726072537072507230))).map Grid.toRows)
private def box30328_23_gram546_run0 : Option (Grid 12) := box30328_23_gram546_run0Rows.map Grid.ofRows
private theorem box30328_23_gram546_run0_eq : (box30328_23_gram544_right.bind (run row30328Orientation.signs 29 0xb0868073607387b086b086a063b880b680736372b052605287b086a0b3a0b2a0a8b7b2a7b0a5a0738073a8538753a67265726072537072507230)) = box30328_23_gram546_run0 := by decide +kernel

private theorem box30328_23_gram546_run : box30328_23_gram544_right.bind (run row30328Orientation.signs 29 0xb0868073607387b086b086a063b880b680736372b052605287b086a0b3a0b2a0a8b7b2a7b0a5a0738073a8538753a67265726072537072507230) = box30328_23_gram546_run0 :=
  box30328_23_gram546_run0_eq

def box30328_23_gram546 : Tree 12 := .close 29 0xb0868073607387b086b086a063b880b680736372b052605287b086a0b3a0b2a0a8b7b2a7b0a5a0738073a8538753a67265726072537072507230
private theorem box30328_23_gram546_checked : box30328_23_gram546.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram544_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram546_run (by decide +kernel)

def box30328_23_gram544 : Tree 12 := .split 29 0x53b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a0b571a5a372b052a1b0b2a072a032a03120a0b5a372b052b2a072a02150 0 7 (128517674419536) box30328_23_gram545 box30328_23_gram546
private theorem box30328_23_gram544_checked : box30328_23_gram544.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram543_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram544_run box30328_23_gram544_left_eq box30328_23_gram544_right_eq box30328_23_gram545_checked box30328_23_gram546_checked

private def box30328_23_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram543_right.bind (run row30328Orientation.signs 32 0x8073805287b0825082b680b68073607386726052873287b065a032a08250873063b882b680b672b58073a37287b086a0b3a0b2a032a063708230a8b7a0b58073a853a372b052605287b0b2a032a0a0b5b0a5a6726572a37253707250))).map Grid.toRows)
private def box30328_23_gram547_run0 : Option (Grid 12) := box30328_23_gram547_run0Rows.map Grid.ofRows
private theorem box30328_23_gram547_run0_eq : (box30328_23_gram543_right.bind (run row30328Orientation.signs 32 0x8073805287b0825082b680b68073607386726052873287b065a032a08250873063b882b680b672b58073a37287b086a0b3a0b2a032a063708230a8b7a0b58073a853a372b052605287b0b2a032a0a0b5b0a5a6726572a37253707250)) = box30328_23_gram547_run0 := by decide +kernel

private def box30328_23_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram547_run0.bind (run row30328Orientation.signs 14 0x8073805287b0825082b680b68073607386726052873287b065a032a0))).map Grid.toRows)
private def box30328_23_gram547_run32 : Option (Grid 12) := box30328_23_gram547_run32Rows.map Grid.ofRows
private theorem box30328_23_gram547_run32_eq : (box30328_23_gram547_run0.bind (run row30328Orientation.signs 14 0x8073805287b0825082b680b68073607386726052873287b065a032a0)) = box30328_23_gram547_run32 := by decide +kernel

private theorem box30328_23_gram547_run : box30328_23_gram543_right.bind (run row30328Orientation.signs 46 0x8073805287b0825082b680b68073607386726052873287b065a032a08250873063b882b680b672b58073a37287b086a0b3a0b2a032a063708230a8b7a0b58073a853a372b052605287b0b2a032a0a0b5b0a5a6726572a37253707250) = box30328_23_gram547_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x8073805287b0825082b680b68073607386726052873287b065a032a08250873063b882b680b672b58073a37287b086a0b3a0b2a032a063708230a8b7a0b58073a853a372b052605287b0b2a032a0a0b5b0a5a6726572a37253707250 box30328_23_gram547_run0_eq (box30328_23_gram547_run32_eq)

def box30328_23_gram547 : Tree 12 := .close 46 0x8073805287b0825082b680b68073607386726052873287b065a032a08250873063b882b680b672b58073a37287b086a0b3a0b2a032a063708230a8b7a0b58073a853a372b052605287b0b2a032a0a0b5b0a5a6726572a37253707250
private theorem box30328_23_gram547_checked : box30328_23_gram547.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram543_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram547_run (by decide +kernel)

def box30328_23_gram543 : Tree 12 := .split 10 0xb052b2a0a0b5b052b2a0a0b5b2a5b0a5ba75b075 0 5 (151290085734442) box30328_23_gram544 box30328_23_gram547
private theorem box30328_23_gram543_checked : box30328_23_gram543.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram542_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram543_run box30328_23_gram543_left_eq box30328_23_gram543_right_eq box30328_23_gram544_checked box30328_23_gram547_checked

private def box30328_23_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram542_right.bind (run row30328Orientation.signs 6 0x8073a8b765a7b3a787b5ba75))).map Grid.toRows)
private def box30328_23_gram548_run0 : Option (Grid 12) := box30328_23_gram548_run0Rows.map Grid.ofRows
private theorem box30328_23_gram548_run0_eq : (box30328_23_gram542_right.bind (run row30328Orientation.signs 6 0x8073a8b765a7b3a787b5ba75)) = box30328_23_gram548_run0 := by decide +kernel

private theorem box30328_23_gram548_run : box30328_23_gram542_right.bind (run row30328Orientation.signs 6 0x8073a8b765a7b3a787b5ba75) = box30328_23_gram548_run0 :=
  box30328_23_gram548_run0_eq

private def box30328_23_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram548_run0 0 0 0 5 (151290085734442) false).map Grid.toRows)
private def box30328_23_gram548_left : Option (Grid 12) := box30328_23_gram548_leftRows.map Grid.ofRows
private theorem box30328_23_gram548_left_eq : splitChild? row30328Orientation.signs box30328_23_gram548_run0 0 0 0 5 (151290085734442) false = box30328_23_gram548_left := by decide +kernel

private def box30328_23_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram548_run0 0 0 0 5 (151290085734442) true).map Grid.toRows)
private def box30328_23_gram548_right : Option (Grid 12) := box30328_23_gram548_rightRows.map Grid.ofRows
private theorem box30328_23_gram548_right_eq : splitChild? row30328Orientation.signs box30328_23_gram548_run0 0 0 0 5 (151290085734442) true = box30328_23_gram548_right := by decide +kernel

private def box30328_23_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram548_left.bind (run row30328Orientation.signs 9 0xa0b5b05272a0b2a6a0b5b0a5a672b0522150))).map Grid.toRows)
private def box30328_23_gram549_run0 : Option (Grid 12) := box30328_23_gram549_run0Rows.map Grid.ofRows
private theorem box30328_23_gram549_run0_eq : (box30328_23_gram548_left.bind (run row30328Orientation.signs 9 0xa0b5b05272a0b2a6a0b5b0a5a672b0522150)) = box30328_23_gram549_run0 := by decide +kernel

private theorem box30328_23_gram549_run : box30328_23_gram548_left.bind (run row30328Orientation.signs 9 0xa0b5b05272a0b2a6a0b5b0a5a672b0522150) = box30328_23_gram549_run0 :=
  box30328_23_gram549_run0_eq

private def box30328_23_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram549_run0 0 0 0 7 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram549_left : Option (Grid 12) := box30328_23_gram549_leftRows.map Grid.ofRows
private theorem box30328_23_gram549_left_eq : splitChild? row30328Orientation.signs box30328_23_gram549_run0 0 0 0 7 (128517674419536) false = box30328_23_gram549_left := by decide +kernel

private def box30328_23_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram549_run0 0 0 0 7 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram549_right : Option (Grid 12) := box30328_23_gram549_rightRows.map Grid.ofRows
private theorem box30328_23_gram549_right_eq : splitChild? row30328Orientation.signs box30328_23_gram549_run0 0 0 0 7 (128517674419536) true = box30328_23_gram549_right := by decide +kernel

private def box30328_23_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram549_left.bind (run row30328Orientation.signs 32 0x806565838073607386536372876286526052653272a0321063b853b782b6a2b5b2758765658386738753825365726372a07272a0b37031708230b3105310321063b853b7a2b5b1a571a58675b275b0736572a172a072b052b271b3a072a03170a2b571a5a372a1723172a072b052b27172a032a0b0a771a5a372a172a07272a0327071203120))).map Grid.toRows)
private def box30328_23_gram550_run0 : Option (Grid 12) := box30328_23_gram550_run0Rows.map Grid.ofRows
private theorem box30328_23_gram550_run0_eq : (box30328_23_gram549_left.bind (run row30328Orientation.signs 32 0x806565838073607386536372876286526052653272a0321063b853b782b6a2b5b2758765658386738753825365726372a07272a0b37031708230b3105310321063b853b7a2b5b1a571a58675b275b0736572a172a072b052b271b3a072a03170a2b571a5a372a1723172a072b052b27172a032a0b0a771a5a372a172a07272a0327071203120)) = box30328_23_gram550_run0 := by decide +kernel

private def box30328_23_gram550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram550_run0.bind (run row30328Orientation.signs 32 0x806565838073607386536372876286526052653272a0321063b853b782b6a2b5b2758765658386738753825365726372a07272a0b37031708230b3105310321063b853b7a2b5))).map Grid.toRows)
private def box30328_23_gram550_run32 : Option (Grid 12) := box30328_23_gram550_run32Rows.map Grid.ofRows
private theorem box30328_23_gram550_run32_eq : (box30328_23_gram550_run0.bind (run row30328Orientation.signs 32 0x806565838073607386536372876286526052653272a0321063b853b782b6a2b5b2758765658386738753825365726372a07272a0b37031708230b3105310321063b853b7a2b5)) = box30328_23_gram550_run32 := by decide +kernel

private def box30328_23_gram550_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram550_run32.bind (run row30328Orientation.signs 3 0x806565838073))).map Grid.toRows)
private def box30328_23_gram550_run64 : Option (Grid 12) := box30328_23_gram550_run64Rows.map Grid.ofRows
private theorem box30328_23_gram550_run64_eq : (box30328_23_gram550_run32.bind (run row30328Orientation.signs 3 0x806565838073)) = box30328_23_gram550_run64 := by decide +kernel

private theorem box30328_23_gram550_run : box30328_23_gram549_left.bind (run row30328Orientation.signs 67 0x806565838073607386536372876286526052653272a0321063b853b782b6a2b5b2758765658386738753825365726372a07272a0b37031708230b3105310321063b853b7a2b5b1a571a58675b275b0736572a172a072b052b271b3a072a03170a2b571a5a372a1723172a072b052b27172a032a0b0a771a5a372a172a07272a0327071203120) = box30328_23_gram550_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x806565838073607386536372876286526052653272a0321063b853b782b6a2b5b2758765658386738753825365726372a07272a0b37031708230b3105310321063b853b7a2b5b1a571a58675b275b0736572a172a072b052b271b3a072a03170a2b571a5a372a1723172a072b052b27172a032a0b0a771a5a372a172a07272a0327071203120 box30328_23_gram550_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x806565838073607386536372876286526052653272a0321063b853b782b6a2b5b2758765658386738753825365726372a07272a0b37031708230b3105310321063b853b7a2b5 box30328_23_gram550_run32_eq (box30328_23_gram550_run64_eq))

def box30328_23_gram550 : Tree 12 := .close 67 0x806565838073607386536372876286526052653272a0321063b853b782b6a2b5b2758765658386738753825365726372a07272a0b37031708230b3105310321063b853b7a2b5b1a571a58675b275b0736572a172a072b052b271b3a072a03170a2b571a5a372a1723172a072b052b27172a032a0b0a771a5a372a172a07272a0327071203120
private theorem box30328_23_gram550_checked : box30328_23_gram550.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram549_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram550_run (by decide +kernel)

private def box30328_23_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram549_right.bind (run row30328Orientation.signs 32 0x7286827676858675876565838763825363728732653272a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b0526052b27186a0b3a072a032a0b1a571a5a6726572a372a172a0726072b052a8b0b2a072a0a1207120b2a7b0a5a0738073327072303120))).map Grid.toRows)
private def box30328_23_gram551_run0 : Option (Grid 12) := box30328_23_gram551_run0Rows.map Grid.ofRows
private theorem box30328_23_gram551_run0_eq : (box30328_23_gram549_right.bind (run row30328Orientation.signs 32 0x7286827676858675876565838763825363728732653272a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b0526052b27186a0b3a072a032a0b1a571a5a6726572a372a172a0726072b052a8b0b2a072a0a1207120b2a7b0a5a0738073327072303120)) = box30328_23_gram551_run0 := by decide +kernel

private def box30328_23_gram551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram551_run0.bind (run row30328Orientation.signs 22 0x7286827676858675876565838763825363728732653272a032a087308230531063b853b782b680b6a2b5b275))).map Grid.toRows)
private def box30328_23_gram551_run32 : Option (Grid 12) := box30328_23_gram551_run32Rows.map Grid.ofRows
private theorem box30328_23_gram551_run32_eq : (box30328_23_gram551_run0.bind (run row30328Orientation.signs 22 0x7286827676858675876565838763825363728732653272a032a087308230531063b853b782b680b6a2b5b275)) = box30328_23_gram551_run32 := by decide +kernel

private theorem box30328_23_gram551_run : box30328_23_gram549_right.bind (run row30328Orientation.signs 54 0x7286827676858675876565838763825363728732653272a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b0526052b27186a0b3a072a032a0b1a571a5a6726572a372a172a0726072b052a8b0b2a072a0a1207120b2a7b0a5a0738073327072303120) = box30328_23_gram551_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x7286827676858675876565838763825363728732653272a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b0526052b27186a0b3a072a032a0b1a571a5a6726572a372a172a0726072b052a8b0b2a072a0a1207120b2a7b0a5a0738073327072303120 box30328_23_gram551_run0_eq (box30328_23_gram551_run32_eq)

def box30328_23_gram551 : Tree 12 := .close 54 0x7286827676858675876565838763825363728732653272a032a087308230531063b853b782b680b6a2b5b275b073a3723172a072b0526052b27186a0b3a072a032a0b1a571a5a6726572a372a172a0726072b052a8b0b2a072a0a1207120b2a7b0a5a0738073327072303120
private theorem box30328_23_gram551_checked : box30328_23_gram551.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram549_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram551_run (by decide +kernel)

def box30328_23_gram549 : Tree 12 := .split 9 0xa0b5b05272a0b2a6a0b5b0a5a672b0522150 0 7 (128517674419536) box30328_23_gram550 box30328_23_gram551
private theorem box30328_23_gram549_checked : box30328_23_gram549.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram548_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram549_run box30328_23_gram549_left_eq box30328_23_gram549_right_eq box30328_23_gram550_checked box30328_23_gram551_checked

private def box30328_23_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram548_right.bind (run row30328Orientation.signs 32 0xa8b771a58073a853875331726052a1b072a032a05310a3b753b7a2b5b1a571a5a6723172a1b0b3a07130a3b7a0b5b1a53172b052a1b0b3a0b2a0a3b7b1a571a5a1b0b3a0a3b7a2b5a0b5b1a5b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a5b0a5b052a1b0b3a0b2a0a2b5a0b5b1a56572a372b052a1b0b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5a372b052b2a0a0b5b0a5b052b2a072a032a0a0b5b0a5a372b05272a0b210a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_23_gram552_run0 : Option (Grid 12) := box30328_23_gram552_run0Rows.map Grid.ofRows
private theorem box30328_23_gram552_run0_eq : (box30328_23_gram548_right.bind (run row30328Orientation.signs 32 0xa8b771a58073a853875331726052a1b072a032a05310a3b753b7a2b5b1a571a5a6723172a1b0b3a07130a3b7a0b5b1a53172b052a1b0b3a0b2a0a3b7b1a571a5a1b0b3a0a3b7a2b5a0b5b1a5b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a5b0a5b052a1b0b3a0b2a0a2b5a0b5b1a56572a372b052a1b0b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5a372b052b2a0a0b5b0a5b052b2a072a032a0a0b5b0a5a372b05272a0b210a0b5b0a5b0522150)) = box30328_23_gram552_run0 := by decide +kernel

private def box30328_23_gram552_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram552_run0.bind (run row30328Orientation.signs 32 0xa8b771a58073a853875331726052a1b072a032a05310a3b753b7a2b5b1a571a5a6723172a1b0b3a07130a3b7a0b5b1a53172b052a1b0b3a0b2a0a3b7b1a571a5a1b0b3a0a3b7a2b5a0b5b1a5b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a5b0a5b052a1b0b3a0b2a0a2b5a0b5b1a56572a372b052a1b0))).map Grid.toRows)
private def box30328_23_gram552_run32 : Option (Grid 12) := box30328_23_gram552_run32Rows.map Grid.ofRows
private theorem box30328_23_gram552_run32_eq : (box30328_23_gram552_run0.bind (run row30328Orientation.signs 32 0xa8b771a58073a853875331726052a1b072a032a05310a3b753b7a2b5b1a571a5a6723172a1b0b3a07130a3b7a0b5b1a53172b052a1b0b3a0b2a0a3b7b1a571a5a1b0b3a0a3b7a2b5a0b5b1a5b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a5b0a5b052a1b0b3a0b2a0a2b5a0b5b1a56572a372b052a1b0)) = box30328_23_gram552_run32 := by decide +kernel

private def box30328_23_gram552_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram552_run32.bind (run row30328Orientation.signs 27 0xa8b771a58073a853875331726052a1b072a032a05310a3b753b7a2b5b1a571a5a6723172a1b0b3a07130a3b7a0b5b1a53172b052a1b0))).map Grid.toRows)
private def box30328_23_gram552_run64 : Option (Grid 12) := box30328_23_gram552_run64Rows.map Grid.ofRows
private theorem box30328_23_gram552_run64_eq : (box30328_23_gram552_run32.bind (run row30328Orientation.signs 27 0xa8b771a58073a853875331726052a1b072a032a05310a3b753b7a2b5b1a571a5a6723172a1b0b3a07130a3b7a0b5b1a53172b052a1b0)) = box30328_23_gram552_run64 := by decide +kernel

private theorem box30328_23_gram552_run : box30328_23_gram548_right.bind (run row30328Orientation.signs 91 0xa8b771a58073a853875331726052a1b072a032a05310a3b753b7a2b5b1a571a5a6723172a1b0b3a07130a3b7a0b5b1a53172b052a1b0b3a0b2a0a3b7b1a571a5a1b0b3a0a3b7a2b5a0b5b1a5b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a5b0a5b052a1b0b3a0b2a0a2b5a0b5b1a56572a372b052a1b0b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5a372b052b2a0a0b5b0a5b052b2a072a032a0a0b5b0a5a372b05272a0b210a0b5b0a5b0522150) = box30328_23_gram552_run64 :=
  run_from_eq row30328Orientation.signs 32 59 0xa8b771a58073a853875331726052a1b072a032a05310a3b753b7a2b5b1a571a5a6723172a1b0b3a07130a3b7a0b5b1a53172b052a1b0b3a0b2a0a3b7b1a571a5a1b0b3a0a3b7a2b5a0b5b1a5b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a5b0a5b052a1b0b3a0b2a0a2b5a0b5b1a56572a372b052a1b0b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5a372b052b2a0a0b5b0a5b052b2a072a032a0a0b5b0a5a372b05272a0b210a0b5b0a5b0522150 box30328_23_gram552_run0_eq (run_from_eq row30328Orientation.signs 32 27 0xa8b771a58073a853875331726052a1b072a032a05310a3b753b7a2b5b1a571a5a6723172a1b0b3a07130a3b7a0b5b1a53172b052a1b0b3a0b2a0a3b7b1a571a5a1b0b3a0a3b7a2b5a0b5b1a5b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a5b0a5b052a1b0b3a0b2a0a2b5a0b5b1a56572a372b052a1b0 box30328_23_gram552_run32_eq (box30328_23_gram552_run64_eq))

private def box30328_23_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram552_run64 0 0 0 7 (128517674419536) false).map Grid.toRows)
private def box30328_23_gram552_left : Option (Grid 12) := box30328_23_gram552_leftRows.map Grid.ofRows
private theorem box30328_23_gram552_left_eq : splitChild? row30328Orientation.signs box30328_23_gram552_run64 0 0 0 7 (128517674419536) false = box30328_23_gram552_left := by decide +kernel

private def box30328_23_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram552_run64 0 0 0 7 (128517674419536) true).map Grid.toRows)
private def box30328_23_gram552_right : Option (Grid 12) := box30328_23_gram552_rightRows.map Grid.ofRows
private theorem box30328_23_gram552_right_eq : splitChild? row30328Orientation.signs box30328_23_gram552_run64 0 0 0 7 (128517674419536) true = box30328_23_gram552_right := by decide +kernel

private def box30328_23_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram552_left.bind (run row30328Orientation.signs 31 0x76535382652063b882b6607386536532b3a032a063b853a7867382536370531063b8a2b58675b275876582a36572a372a0726072b3a072a0317082307130))).map Grid.toRows)
private def box30328_23_gram553_run0 : Option (Grid 12) := box30328_23_gram553_run0Rows.map Grid.ofRows
private theorem box30328_23_gram553_run0_eq : (box30328_23_gram552_left.bind (run row30328Orientation.signs 31 0x76535382652063b882b6607386536532b3a032a063b853a7867382536370531063b8a2b58675b275876582a36572a372a0726072b3a072a0317082307130)) = box30328_23_gram553_run0 := by decide +kernel

private theorem box30328_23_gram553_run : box30328_23_gram552_left.bind (run row30328Orientation.signs 31 0x76535382652063b882b6607386536532b3a032a063b853a7867382536370531063b8a2b58675b275876582a36572a372a0726072b3a072a0317082307130) = box30328_23_gram553_run0 :=
  box30328_23_gram553_run0_eq

def box30328_23_gram553 : Tree 12 := .close 31 0x76535382652063b882b6607386536532b3a032a063b853a7867382536370531063b8a2b58675b275876582a36572a372a0726072b3a072a0317082307130
private theorem box30328_23_gram553_checked : box30328_23_gram553.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram552_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram553_run (by decide +kernel)

private def box30328_23_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram552_right.bind (run row30328Orientation.signs 32 0x85638653538263727632653232a08250531063b853a782b680b6a2b5b0a5b27586738073a37263723172a072b052605287b0b3a0b2a072a032a063b8b2a7a0b5b0a5a07380736572a37287b086a0b3a082307230))).map Grid.toRows)
private def box30328_23_gram554_run0 : Option (Grid 12) := box30328_23_gram554_run0Rows.map Grid.ofRows
private theorem box30328_23_gram554_run0_eq : (box30328_23_gram552_right.bind (run row30328Orientation.signs 32 0x85638653538263727632653232a08250531063b853a782b680b6a2b5b0a5b27586738073a37263723172a072b052605287b0b3a0b2a072a032a063b8b2a7a0b5b0a5a07380736572a37287b086a0b3a082307230)) = box30328_23_gram554_run0 := by decide +kernel

private def box30328_23_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram554_run0.bind (run row30328Orientation.signs 10 0x85638653538263727632653232a08250531063b8))).map Grid.toRows)
private def box30328_23_gram554_run32 : Option (Grid 12) := box30328_23_gram554_run32Rows.map Grid.ofRows
private theorem box30328_23_gram554_run32_eq : (box30328_23_gram554_run0.bind (run row30328Orientation.signs 10 0x85638653538263727632653232a08250531063b8)) = box30328_23_gram554_run32 := by decide +kernel

private theorem box30328_23_gram554_run : box30328_23_gram552_right.bind (run row30328Orientation.signs 42 0x85638653538263727632653232a08250531063b853a782b680b6a2b5b0a5b27586738073a37263723172a072b052605287b0b3a0b2a072a032a063b8b2a7a0b5b0a5a07380736572a37287b086a0b3a082307230) = box30328_23_gram554_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x85638653538263727632653232a08250531063b853a782b680b6a2b5b0a5b27586738073a37263723172a072b052605287b0b3a0b2a072a032a063b8b2a7a0b5b0a5a07380736572a37287b086a0b3a082307230 box30328_23_gram554_run0_eq (box30328_23_gram554_run32_eq)

def box30328_23_gram554 : Tree 12 := .close 42 0x85638653538263727632653232a08250531063b853a782b680b6a2b5b0a5b27586738073a37263723172a072b052605287b0b3a0b2a072a032a063b8b2a7a0b5b0a5a07380736572a37287b086a0b3a082307230
private theorem box30328_23_gram554_checked : box30328_23_gram554.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram552_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram554_run (by decide +kernel)

def box30328_23_gram552 : Tree 12 := .split 91 0xa8b771a58073a853875331726052a1b072a032a05310a3b753b7a2b5b1a571a5a6723172a1b0b3a07130a3b7a0b5b1a53172b052a1b0b3a0b2a0a3b7b1a571a5a1b0b3a0a3b7a2b5a0b5b1a5b052a1b0b3a0b2a032a0a3b7a2b5a0b5b1a5b0a5b052a1b0b3a0b2a0a2b5a0b5b1a56572a372b052a1b0b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5a372b052b2a0a0b5b0a5b052b2a072a032a0a0b5b0a5a372b05272a0b210a0b5b0a5b0522150 0 7 (128517674419536) box30328_23_gram553 box30328_23_gram554
private theorem box30328_23_gram552_checked : box30328_23_gram552.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram548_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram552_run box30328_23_gram552_left_eq box30328_23_gram552_right_eq box30328_23_gram553_checked box30328_23_gram554_checked

def box30328_23_gram548 : Tree 12 := .split 6 0x8073a8b765a7b3a787b5ba75 0 5 (151290085734442) box30328_23_gram549 box30328_23_gram552
private theorem box30328_23_gram548_checked : box30328_23_gram548.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram542_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram548_run box30328_23_gram548_left_eq box30328_23_gram548_right_eq box30328_23_gram549_checked box30328_23_gram552_checked

def box30328_23_gram542 : Tree 12 := .split 2 0x63723270 5 7 (-145926923221783) box30328_23_gram543 box30328_23_gram548
private theorem box30328_23_gram542_checked : box30328_23_gram542.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram541_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram542_run box30328_23_gram542_left_eq box30328_23_gram542_right_eq box30328_23_gram543_checked box30328_23_gram548_checked

private def box30328_23_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram541_right.bind (run row30328Orientation.signs 18 0xb0766572a07265a072a060526572a07272a0a072a85072a6a0738073a672637232707230))).map Grid.toRows)
private def box30328_23_gram555_run0 : Option (Grid 12) := box30328_23_gram555_run0Rows.map Grid.ofRows
private theorem box30328_23_gram555_run0_eq : (box30328_23_gram541_right.bind (run row30328Orientation.signs 18 0xb0766572a07265a072a060526572a07272a0a072a85072a6a0738073a672637232707230)) = box30328_23_gram555_run0 := by decide +kernel

private theorem box30328_23_gram555_run : box30328_23_gram541_right.bind (run row30328Orientation.signs 18 0xb0766572a07265a072a060526572a07272a0a072a85072a6a0738073a672637232707230) = box30328_23_gram555_run0 :=
  box30328_23_gram555_run0_eq

private def box30328_23_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram555_run0 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram555_left : Option (Grid 12) := box30328_23_gram555_leftRows.map Grid.ofRows
private theorem box30328_23_gram555_left_eq : splitChild? row30328Orientation.signs box30328_23_gram555_run0 0 0 5 7 (-145926923221783) false = box30328_23_gram555_left := by decide +kernel

private def box30328_23_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram555_run0 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram555_right : Option (Grid 12) := box30328_23_gram555_rightRows.map Grid.ofRows
private theorem box30328_23_gram555_right_eq : splitChild? row30328Orientation.signs box30328_23_gram555_run0 0 0 5 7 (-145926923221783) true = box30328_23_gram555_right := by decide +kernel

private def box30328_23_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram555_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram556_run0 : Option (Grid 12) := box30328_23_gram556_run0Rows.map Grid.ofRows
private theorem box30328_23_gram556_run0_eq : (box30328_23_gram555_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram556_run0 := by decide +kernel

private theorem box30328_23_gram556_run : box30328_23_gram555_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram556_run0 :=
  box30328_23_gram556_run0_eq

def box30328_23_gram556 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram556_checked : box30328_23_gram556.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram555_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram556_run (by decide +kernel)

private def box30328_23_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram555_right.bind (run row30328Orientation.signs 32 0xa086a0b5a875b08380736073a672b05280526052a8b087b086b086a0b3a0b2a072a082508730823063b8b2a782b680b6b376a2b5a0b5b0a580736572a372b052605287b086a0b2a072a063b8a8b7b3a7b2a7b0a7b37687b5a0b5b0a5ba75a6726572605272a063708650))).map Grid.toRows)
private def box30328_23_gram557_run0 : Option (Grid 12) := box30328_23_gram557_run0Rows.map Grid.ofRows
private theorem box30328_23_gram557_run0_eq : (box30328_23_gram555_right.bind (run row30328Orientation.signs 32 0xa086a0b5a875b08380736073a672b05280526052a8b087b086b086a0b3a0b2a072a082508730823063b8b2a782b680b6b376a2b5a0b5b0a580736572a372b052605287b086a0b2a072a063b8a8b7b3a7b2a7b0a7b37687b5a0b5b0a5ba75a6726572605272a063708650)) = box30328_23_gram557_run0 := by decide +kernel

private def box30328_23_gram557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram557_run0.bind (run row30328Orientation.signs 21 0xa086a0b5a875b08380736073a672b05280526052a8b087b086b086a0b3a0b2a072a082508730823063b8))).map Grid.toRows)
private def box30328_23_gram557_run32 : Option (Grid 12) := box30328_23_gram557_run32Rows.map Grid.ofRows
private theorem box30328_23_gram557_run32_eq : (box30328_23_gram557_run0.bind (run row30328Orientation.signs 21 0xa086a0b5a875b08380736073a672b05280526052a8b087b086b086a0b3a0b2a072a082508730823063b8)) = box30328_23_gram557_run32 := by decide +kernel

private theorem box30328_23_gram557_run : box30328_23_gram555_right.bind (run row30328Orientation.signs 53 0xa086a0b5a875b08380736073a672b05280526052a8b087b086b086a0b3a0b2a072a082508730823063b8b2a782b680b6b376a2b5a0b5b0a580736572a372b052605287b086a0b2a072a063b8a8b7b3a7b2a7b0a7b37687b5a0b5b0a5ba75a6726572605272a063708650) = box30328_23_gram557_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0xa086a0b5a875b08380736073a672b05280526052a8b087b086b086a0b3a0b2a072a082508730823063b8b2a782b680b6b376a2b5a0b5b0a580736572a372b052605287b086a0b2a072a063b8a8b7b3a7b2a7b0a7b37687b5a0b5b0a5ba75a6726572605272a063708650 box30328_23_gram557_run0_eq (box30328_23_gram557_run32_eq)

def box30328_23_gram557 : Tree 12 := .close 53 0xa086a0b5a875b08380736073a672b05280526052a8b087b086b086a0b3a0b2a072a082508730823063b8b2a782b680b6b376a2b5a0b5b0a580736572a372b052605287b086a0b2a072a063b8a8b7b3a7b2a7b0a7b37687b5a0b5b0a5ba75a6726572605272a063708650
private theorem box30328_23_gram557_checked : box30328_23_gram557.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram555_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram557_run (by decide +kernel)

def box30328_23_gram555 : Tree 12 := .split 18 0xb0766572a07265a072a060526572a07272a0a072a85072a6a0738073a672637232707230 5 7 (-145926923221783) box30328_23_gram556 box30328_23_gram557
private theorem box30328_23_gram555_checked : box30328_23_gram555.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram541_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram555_run box30328_23_gram555_left_eq box30328_23_gram555_right_eq box30328_23_gram556_checked box30328_23_gram557_checked

def box30328_23_gram541 : Tree 12 := .split 0 0x0 0 7 (139903880076989) box30328_23_gram542 box30328_23_gram555
theorem box30328_23_gram541_checked : box30328_23_gram541.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram521_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram541_run box30328_23_gram541_left_eq box30328_23_gram541_right_eq box30328_23_gram542_checked box30328_23_gram555_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
