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
private theorem box30328_22_gram509_run : box30328_22_gram489_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram489_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram489_right

private def box30328_22_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram489_right 0 0 0 7 (139583736444561) false).map Grid.toRows)
private def box30328_22_gram509_left : Option (Grid 12) := box30328_22_gram509_leftRows.map Grid.ofRows
private theorem box30328_22_gram509_left_eq : splitChild? row30328Orientation.signs box30328_22_gram489_right 0 0 0 7 (139583736444561) false = box30328_22_gram509_left := by decide +kernel

private def box30328_22_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram489_right 0 0 0 7 (139583736444561) true).map Grid.toRows)
private def box30328_22_gram509_right : Option (Grid 12) := box30328_22_gram509_rightRows.map Grid.ofRows
private theorem box30328_22_gram509_right_eq : splitChild? row30328Orientation.signs box30328_22_gram489_right 0 0 0 7 (139583736444561) true = box30328_22_gram509_right := by decide +kernel

private def box30328_22_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram509_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_22_gram510_run0 : Option (Grid 12) := box30328_22_gram510_run0Rows.map Grid.ofRows
private theorem box30328_22_gram510_run0_eq : (box30328_22_gram509_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_22_gram510_run0 := by decide +kernel

private theorem box30328_22_gram510_run : box30328_22_gram509_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_22_gram510_run0 :=
  box30328_22_gram510_run0_eq

private def box30328_22_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram510_run0 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram510_left : Option (Grid 12) := box30328_22_gram510_leftRows.map Grid.ofRows
private theorem box30328_22_gram510_left_eq : splitChild? row30328Orientation.signs box30328_22_gram510_run0 0 0 5 7 (-145365376474197) false = box30328_22_gram510_left := by decide +kernel

private def box30328_22_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram510_run0 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram510_right : Option (Grid 12) := box30328_22_gram510_rightRows.map Grid.ofRows
private theorem box30328_22_gram510_right_eq : splitChild? row30328Orientation.signs box30328_22_gram510_run0 0 0 5 7 (-145365376474197) true = box30328_22_gram510_right := by decide +kernel

private def box30328_22_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram510_left.bind (run row30328Orientation.signs 17 0xa372b052b2a072a032a0a0b56572a372b052b2a072a0b052a0b5b2a5b0a5ba75b075))).map Grid.toRows)
private def box30328_22_gram511_run0 : Option (Grid 12) := box30328_22_gram511_run0Rows.map Grid.ofRows
private theorem box30328_22_gram511_run0_eq : (box30328_22_gram510_left.bind (run row30328Orientation.signs 17 0xa372b052b2a072a032a0a0b56572a372b052b2a072a0b052a0b5b2a5b0a5ba75b075)) = box30328_22_gram511_run0 := by decide +kernel

private theorem box30328_22_gram511_run : box30328_22_gram510_left.bind (run row30328Orientation.signs 17 0xa372b052b2a072a032a0a0b56572a372b052b2a072a0b052a0b5b2a5b0a5ba75b075) = box30328_22_gram511_run0 :=
  box30328_22_gram511_run0_eq

private def box30328_22_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram511_run0 0 0 0 5 (150992513048507) false).map Grid.toRows)
private def box30328_22_gram511_left : Option (Grid 12) := box30328_22_gram511_leftRows.map Grid.ofRows
private theorem box30328_22_gram511_left_eq : splitChild? row30328Orientation.signs box30328_22_gram511_run0 0 0 0 5 (150992513048507) false = box30328_22_gram511_left := by decide +kernel

private def box30328_22_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram511_run0 0 0 0 5 (150992513048507) true).map Grid.toRows)
private def box30328_22_gram511_right : Option (Grid 12) := box30328_22_gram511_rightRows.map Grid.ofRows
private theorem box30328_22_gram511_right_eq : splitChild? row30328Orientation.signs box30328_22_gram511_run0 0 0 0 5 (150992513048507) true = box30328_22_gram511_right := by decide +kernel

private def box30328_22_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram511_left.bind (run row30328Orientation.signs 32 0x53b73172b3a07130a3b73172b3a032a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a072a0a0b571a5a372b052a1b0b2a072a032a03120a0b5b052b2a02150))).map Grid.toRows)
private def box30328_22_gram512_run0 : Option (Grid 12) := box30328_22_gram512_run0Rows.map Grid.ofRows
private theorem box30328_22_gram512_run0_eq : (box30328_22_gram511_left.bind (run row30328Orientation.signs 32 0x53b73172b3a07130a3b73172b3a032a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a072a0a0b571a5a372b052a1b0b2a072a032a03120a0b5b052b2a02150)) = box30328_22_gram512_run0 := by decide +kernel

private theorem box30328_22_gram512_run : box30328_22_gram511_left.bind (run row30328Orientation.signs 32 0x53b73172b3a07130a3b73172b3a032a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a072a0a0b571a5a372b052a1b0b2a072a032a03120a0b5b052b2a02150) = box30328_22_gram512_run0 :=
  box30328_22_gram512_run0_eq

private def box30328_22_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram512_run0 0 0 0 7 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram512_left : Option (Grid 12) := box30328_22_gram512_leftRows.map Grid.ofRows
private theorem box30328_22_gram512_left_eq : splitChild? row30328Orientation.signs box30328_22_gram512_run0 0 0 0 7 (128174959840615) false = box30328_22_gram512_left := by decide +kernel

private def box30328_22_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram512_run0 0 0 0 7 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram512_right : Option (Grid 12) := box30328_22_gram512_rightRows.map Grid.ofRows
private theorem box30328_22_gram512_right_eq : splitChild? row30328Orientation.signs box30328_22_gram512_run0 0 0 0 7 (128174959840615) true = box30328_22_gram512_right := by decide +kernel

private def box30328_22_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram512_left.bind (run row30328Orientation.signs 32 0x6520658787656583607387326532873063b882b680b686a0b2a0a853a672a3726372a8b0a8b780738753a253a3725310321053b7b0736052b3a031706572a372317271b072a0))).map Grid.toRows)
private def box30328_22_gram513_run0 : Option (Grid 12) := box30328_22_gram513_run0Rows.map Grid.ofRows
private theorem box30328_22_gram513_run0_eq : (box30328_22_gram512_left.bind (run row30328Orientation.signs 32 0x6520658787656583607387326532873063b882b680b686a0b2a0a853a672a3726372a8b0a8b780738753a253a3725310321053b7b0736052b3a031706572a372317271b072a0)) = box30328_22_gram513_run0 := by decide +kernel

private def box30328_22_gram513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram513_run0.bind (run row30328Orientation.signs 3 0x652065878765))).map Grid.toRows)
private def box30328_22_gram513_run32 : Option (Grid 12) := box30328_22_gram513_run32Rows.map Grid.ofRows
private theorem box30328_22_gram513_run32_eq : (box30328_22_gram513_run0.bind (run row30328Orientation.signs 3 0x652065878765)) = box30328_22_gram513_run32 := by decide +kernel

private theorem box30328_22_gram513_run : box30328_22_gram512_left.bind (run row30328Orientation.signs 35 0x6520658787656583607387326532873063b882b680b686a0b2a0a853a672a3726372a8b0a8b780738753a253a3725310321053b7b0736052b3a031706572a372317271b072a0) = box30328_22_gram513_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x6520658787656583607387326532873063b882b680b686a0b2a0a853a672a3726372a8b0a8b780738753a253a3725310321053b7b0736052b3a031706572a372317271b072a0 box30328_22_gram513_run0_eq (box30328_22_gram513_run32_eq)

def box30328_22_gram513 : Tree 12 := .close 35 0x6520658787656583607387326532873063b882b680b686a0b2a0a853a672a3726372a8b0a8b780738753a253a3725310321053b7b0736052b3a031706572a372317271b072a0
private theorem box30328_22_gram513_checked : box30328_22_gram513.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram512_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram513_run (by decide +kernel)

private def box30328_22_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram512_right.bind (run row30328Orientation.signs 32 0xb08680736073605287b086b086a063b880b6807365726372b052605287b086a0b3a0b2a072a0a8b7b2a7b0a5a0738073a8538753a6726572a3726072725072305310))).map Grid.toRows)
private def box30328_22_gram514_run0 : Option (Grid 12) := box30328_22_gram514_run0Rows.map Grid.ofRows
private theorem box30328_22_gram514_run0_eq : (box30328_22_gram512_right.bind (run row30328Orientation.signs 32 0xb08680736073605287b086b086a063b880b6807365726372b052605287b086a0b3a0b2a072a0a8b7b2a7b0a5a0738073a8538753a6726572a3726072725072305310)) = box30328_22_gram514_run0 := by decide +kernel

private def box30328_22_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram514_run0.bind (run row30328Orientation.signs 1 0xb086))).map Grid.toRows)
private def box30328_22_gram514_run32 : Option (Grid 12) := box30328_22_gram514_run32Rows.map Grid.ofRows
private theorem box30328_22_gram514_run32_eq : (box30328_22_gram514_run0.bind (run row30328Orientation.signs 1 0xb086)) = box30328_22_gram514_run32 := by decide +kernel

private theorem box30328_22_gram514_run : box30328_22_gram512_right.bind (run row30328Orientation.signs 33 0xb08680736073605287b086b086a063b880b6807365726372b052605287b086a0b3a0b2a072a0a8b7b2a7b0a5a0738073a8538753a6726572a3726072725072305310) = box30328_22_gram514_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0xb08680736073605287b086b086a063b880b6807365726372b052605287b086a0b3a0b2a072a0a8b7b2a7b0a5a0738073a8538753a6726572a3726072725072305310 box30328_22_gram514_run0_eq (box30328_22_gram514_run32_eq)

def box30328_22_gram514 : Tree 12 := .close 33 0xb08680736073605287b086b086a063b880b6807365726372b052605287b086a0b3a0b2a072a0a8b7b2a7b0a5a0738073a8538753a6726572a3726072725072305310
private theorem box30328_22_gram514_checked : box30328_22_gram514.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram512_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram514_run (by decide +kernel)

def box30328_22_gram512 : Tree 12 := .split 32 0x53b73172b3a07130a3b73172b3a032a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a0a3b7b3a072a0a0b571a5a372b052a1b0b2a072a032a03120a0b5b052b2a02150 0 7 (128174959840615) box30328_22_gram513 box30328_22_gram514
private theorem box30328_22_gram512_checked : box30328_22_gram512.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram511_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram512_run box30328_22_gram512_left_eq box30328_22_gram512_right_eq box30328_22_gram513_checked box30328_22_gram514_checked

private def box30328_22_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram511_right.bind (run row30328Orientation.signs 32 0x65206587607387b0873063b880b680736073605287b086a0b3a063b880b68073a853a6726572a372b052a8b087b086a0b3a0b2a032a06370a8b753b772b5a0b58073a853a372b052605287b065a0b3a0b2a032a0a0b5b0a5a6726572a372b0526052b2a032a053707250))).map Grid.toRows)
private def box30328_22_gram515_run0 : Option (Grid 12) := box30328_22_gram515_run0Rows.map Grid.ofRows
private theorem box30328_22_gram515_run0_eq : (box30328_22_gram511_right.bind (run row30328Orientation.signs 32 0x65206587607387b0873063b880b680736073605287b086a0b3a063b880b68073a853a6726572a372b052a8b087b086a0b3a0b2a032a06370a8b753b772b5a0b58073a853a372b052605287b065a0b3a0b2a032a0a0b5b0a5a6726572a372b0526052b2a032a053707250)) = box30328_22_gram515_run0 := by decide +kernel

private def box30328_22_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram515_run0.bind (run row30328Orientation.signs 21 0x65206587607387b0873063b880b680736073605287b086a0b3a063b880b68073a853a6726572a372b052))).map Grid.toRows)
private def box30328_22_gram515_run32 : Option (Grid 12) := box30328_22_gram515_run32Rows.map Grid.ofRows
private theorem box30328_22_gram515_run32_eq : (box30328_22_gram515_run0.bind (run row30328Orientation.signs 21 0x65206587607387b0873063b880b680736073605287b086a0b3a063b880b68073a853a6726572a372b052)) = box30328_22_gram515_run32 := by decide +kernel

private theorem box30328_22_gram515_run : box30328_22_gram511_right.bind (run row30328Orientation.signs 53 0x65206587607387b0873063b880b680736073605287b086a0b3a063b880b68073a853a6726572a372b052a8b087b086a0b3a0b2a032a06370a8b753b772b5a0b58073a853a372b052605287b065a0b3a0b2a032a0a0b5b0a5a6726572a372b0526052b2a032a053707250) = box30328_22_gram515_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x65206587607387b0873063b880b680736073605287b086a0b3a063b880b68073a853a6726572a372b052a8b087b086a0b3a0b2a032a06370a8b753b772b5a0b58073a853a372b052605287b065a0b3a0b2a032a0a0b5b0a5a6726572a372b0526052b2a032a053707250 box30328_22_gram515_run0_eq (box30328_22_gram515_run32_eq)

def box30328_22_gram515 : Tree 12 := .close 53 0x65206587607387b0873063b880b680736073605287b086a0b3a063b880b68073a853a6726572a372b052a8b087b086a0b3a0b2a032a06370a8b753b772b5a0b58073a853a372b052605287b065a0b3a0b2a032a0a0b5b0a5a6726572a372b0526052b2a032a053707250
private theorem box30328_22_gram515_checked : box30328_22_gram515.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram511_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram515_run (by decide +kernel)

def box30328_22_gram511 : Tree 12 := .split 17 0xa372b052b2a072a032a0a0b56572a372b052b2a072a0b052a0b5b2a5b0a5ba75b075 0 5 (150992513048507) box30328_22_gram512 box30328_22_gram515
private theorem box30328_22_gram511_checked : box30328_22_gram511.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram510_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram511_run box30328_22_gram511_left_eq box30328_22_gram511_right_eq box30328_22_gram512_checked box30328_22_gram515_checked

private def box30328_22_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram510_right.bind (run row30328Orientation.signs 5 0xa8b765a7b3a787b5ba75))).map Grid.toRows)
private def box30328_22_gram516_run0 : Option (Grid 12) := box30328_22_gram516_run0Rows.map Grid.ofRows
private theorem box30328_22_gram516_run0_eq : (box30328_22_gram510_right.bind (run row30328Orientation.signs 5 0xa8b765a7b3a787b5ba75)) = box30328_22_gram516_run0 := by decide +kernel

private theorem box30328_22_gram516_run : box30328_22_gram510_right.bind (run row30328Orientation.signs 5 0xa8b765a7b3a787b5ba75) = box30328_22_gram516_run0 :=
  box30328_22_gram516_run0_eq

private def box30328_22_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram516_run0 0 0 0 5 (150992513048507) false).map Grid.toRows)
private def box30328_22_gram516_left : Option (Grid 12) := box30328_22_gram516_leftRows.map Grid.ofRows
private theorem box30328_22_gram516_left_eq : splitChild? row30328Orientation.signs box30328_22_gram516_run0 0 0 0 5 (150992513048507) false = box30328_22_gram516_left := by decide +kernel

private def box30328_22_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram516_run0 0 0 0 5 (150992513048507) true).map Grid.toRows)
private def box30328_22_gram516_right : Option (Grid 12) := box30328_22_gram516_rightRows.map Grid.ofRows
private theorem box30328_22_gram516_right_eq : splitChild? row30328Orientation.signs box30328_22_gram516_run0 0 0 0 5 (150992513048507) true = box30328_22_gram516_right := by decide +kernel

private def box30328_22_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram516_left.bind (run row30328Orientation.signs 6 0x72a0a0b5b0a5b052b2a62150))).map Grid.toRows)
private def box30328_22_gram517_run0 : Option (Grid 12) := box30328_22_gram517_run0Rows.map Grid.ofRows
private theorem box30328_22_gram517_run0_eq : (box30328_22_gram516_left.bind (run row30328Orientation.signs 6 0x72a0a0b5b0a5b052b2a62150)) = box30328_22_gram517_run0 := by decide +kernel

private theorem box30328_22_gram517_run : box30328_22_gram516_left.bind (run row30328Orientation.signs 6 0x72a0a0b5b0a5b052b2a62150) = box30328_22_gram517_run0 :=
  box30328_22_gram517_run0_eq

private def box30328_22_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram517_run0 0 0 0 7 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram517_left : Option (Grid 12) := box30328_22_gram517_leftRows.map Grid.ofRows
private theorem box30328_22_gram517_left_eq : splitChild? row30328Orientation.signs box30328_22_gram517_run0 0 0 0 7 (128174959840615) false = box30328_22_gram517_left := by decide +kernel

private def box30328_22_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram517_run0 0 0 0 7 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram517_right : Option (Grid 12) := box30328_22_gram517_rightRows.map Grid.ofRows
private theorem box30328_22_gram517_right_eq : splitChild? row30328Orientation.signs box30328_22_gram517_run0 0 0 0 7 (128174959840615) true = box30328_22_gram517_right := by decide +kernel

private def box30328_22_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram517_left.bind (run row30328Orientation.signs 32 0x6532321063b853b7658386536372653272a0b3703170b3105310321063b853b7a2b5b1a571a58675b275a175b0736572b3a072a03170a2b571a5a372a1723172a072b052b27172a032a0b0a771a5a372a172a07272a0327071203120))).map Grid.toRows)
private def box30328_22_gram518_run0 : Option (Grid 12) := box30328_22_gram518_run0Rows.map Grid.ofRows
private theorem box30328_22_gram518_run0_eq : (box30328_22_gram517_left.bind (run row30328Orientation.signs 32 0x6532321063b853b7658386536372653272a0b3703170b3105310321063b853b7a2b5b1a571a58675b275a175b0736572b3a072a03170a2b571a5a372a1723172a072b052b27172a032a0b0a771a5a372a172a07272a0327071203120)) = box30328_22_gram518_run0 := by decide +kernel

private def box30328_22_gram518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram518_run0.bind (run row30328Orientation.signs 14 0x6532321063b853b7658386536372653272a0b3703170b31053103210))).map Grid.toRows)
private def box30328_22_gram518_run32 : Option (Grid 12) := box30328_22_gram518_run32Rows.map Grid.ofRows
private theorem box30328_22_gram518_run32_eq : (box30328_22_gram518_run0.bind (run row30328Orientation.signs 14 0x6532321063b853b7658386536372653272a0b3703170b31053103210)) = box30328_22_gram518_run32 := by decide +kernel

private theorem box30328_22_gram518_run : box30328_22_gram517_left.bind (run row30328Orientation.signs 46 0x6532321063b853b7658386536372653272a0b3703170b3105310321063b853b7a2b5b1a571a58675b275a175b0736572b3a072a03170a2b571a5a372a1723172a072b052b27172a032a0b0a771a5a372a172a07272a0327071203120) = box30328_22_gram518_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x6532321063b853b7658386536372653272a0b3703170b3105310321063b853b7a2b5b1a571a58675b275a175b0736572b3a072a03170a2b571a5a372a1723172a072b052b27172a032a0b0a771a5a372a172a07272a0327071203120 box30328_22_gram518_run0_eq (box30328_22_gram518_run32_eq)

def box30328_22_gram518 : Tree 12 := .close 46 0x6532321063b853b7658386536372653272a0b3703170b3105310321063b853b7a2b5b1a571a58675b275a175b0736572b3a072a03170a2b571a5a372a1723172a072b052b27172a032a0b0a771a5a372a172a07272a0327071203120
private theorem box30328_22_gram518_checked : box30328_22_gram518.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram517_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram518_run (by decide +kernel)

private def box30328_22_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram517_right.bind (run row30328Orientation.signs 32 0x327672b5768563858675b2758765b2656583876372638653637287327632653272a032a082508730531063b853b782b680b6a2b5b275a3723172a0726072b052b27186a0b3a072a032a0b2a771a5a672a372a172a0726072b052a8b0b2a072a08230a1207120b2a7b0a7a0738073a072327072303120))).map Grid.toRows)
private def box30328_22_gram519_run0 : Option (Grid 12) := box30328_22_gram519_run0Rows.map Grid.ofRows
private theorem box30328_22_gram519_run0_eq : (box30328_22_gram517_right.bind (run row30328Orientation.signs 32 0x327672b5768563858675b2758765b2656583876372638653637287327632653272a032a082508730531063b853b782b680b6a2b5b275a3723172a0726072b052b27186a0b3a072a032a0b2a771a5a672a372a172a0726072b052a8b0b2a072a08230a1207120b2a7b0a7a0738073a072327072303120)) = box30328_22_gram519_run0 := by decide +kernel

private def box30328_22_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram519_run0.bind (run row30328Orientation.signs 27 0x327672b5768563858675b2758765b2656583876372638653637287327632653272a032a082508730531063b853b782b680b6a2b5b275))).map Grid.toRows)
private def box30328_22_gram519_run32 : Option (Grid 12) := box30328_22_gram519_run32Rows.map Grid.ofRows
private theorem box30328_22_gram519_run32_eq : (box30328_22_gram519_run0.bind (run row30328Orientation.signs 27 0x327672b5768563858675b2758765b2656583876372638653637287327632653272a032a082508730531063b853b782b680b6a2b5b275)) = box30328_22_gram519_run32 := by decide +kernel

private theorem box30328_22_gram519_run : box30328_22_gram517_right.bind (run row30328Orientation.signs 59 0x327672b5768563858675b2758765b2656583876372638653637287327632653272a032a082508730531063b853b782b680b6a2b5b275a3723172a0726072b052b27186a0b3a072a032a0b2a771a5a672a372a172a0726072b052a8b0b2a072a08230a1207120b2a7b0a7a0738073a072327072303120) = box30328_22_gram519_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x327672b5768563858675b2758765b2656583876372638653637287327632653272a032a082508730531063b853b782b680b6a2b5b275a3723172a0726072b052b27186a0b3a072a032a0b2a771a5a672a372a172a0726072b052a8b0b2a072a08230a1207120b2a7b0a7a0738073a072327072303120 box30328_22_gram519_run0_eq (box30328_22_gram519_run32_eq)

def box30328_22_gram519 : Tree 12 := .close 59 0x327672b5768563858675b2758765b2656583876372638653637287327632653272a032a082508730531063b853b782b680b6a2b5b275a3723172a0726072b052b27186a0b3a072a032a0b2a771a5a672a372a172a0726072b052a8b0b2a072a08230a1207120b2a7b0a7a0738073a072327072303120
private theorem box30328_22_gram519_checked : box30328_22_gram519.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram517_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram519_run (by decide +kernel)

def box30328_22_gram517 : Tree 12 := .split 6 0x72a0a0b5b0a5b052b2a62150 0 7 (128174959840615) box30328_22_gram518 box30328_22_gram519
private theorem box30328_22_gram517_checked : box30328_22_gram517.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram516_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram517_run box30328_22_gram517_left_eq box30328_22_gram517_right_eq box30328_22_gram518_checked box30328_22_gram519_checked

private def box30328_22_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram516_right.bind (run row30328Orientation.signs 32 0xa3b753b771a53172a1b0b3a072a032a07130a3b7a2b5b1a571a53172a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b052a1b0b3a0b2a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5a372b052b2a0a0b5b0a5b052b2a072a0b052b210a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_22_gram520_run0 : Option (Grid 12) := box30328_22_gram520_run0Rows.map Grid.ofRows
private theorem box30328_22_gram520_run0_eq : (box30328_22_gram516_right.bind (run row30328Orientation.signs 32 0xa3b753b771a53172a1b0b3a072a032a07130a3b7a2b5b1a571a53172a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b052a1b0b3a0b2a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5a372b052b2a0a0b5b0a5b052b2a072a0b052b210a0b5b0a5b0522150)) = box30328_22_gram520_run0 := by decide +kernel

private def box30328_22_gram520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram520_run0.bind (run row30328Orientation.signs 27 0xa3b753b771a53172a1b0b3a072a032a07130a3b7a2b5b1a571a53172a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b052a1b0b3a0b2a0))).map Grid.toRows)
private def box30328_22_gram520_run32 : Option (Grid 12) := box30328_22_gram520_run32Rows.map Grid.ofRows
private theorem box30328_22_gram520_run32_eq : (box30328_22_gram520_run0.bind (run row30328Orientation.signs 27 0xa3b753b771a53172a1b0b3a072a032a07130a3b7a2b5b1a571a53172a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b052a1b0b3a0b2a0)) = box30328_22_gram520_run32 := by decide +kernel

private theorem box30328_22_gram520_run : box30328_22_gram516_right.bind (run row30328Orientation.signs 59 0xa3b753b771a53172a1b0b3a072a032a07130a3b7a2b5b1a571a53172a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b052a1b0b3a0b2a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5a372b052b2a0a0b5b0a5b052b2a072a0b052b210a0b5b0a5b0522150) = box30328_22_gram520_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0xa3b753b771a53172a1b0b3a072a032a07130a3b7a2b5b1a571a53172a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b052a1b0b3a0b2a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5a372b052b2a0a0b5b0a5b052b2a072a0b052b210a0b5b0a5b0522150 box30328_22_gram520_run0_eq (box30328_22_gram520_run32_eq)

private def box30328_22_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram520_run32 0 0 0 7 (128174959840615) false).map Grid.toRows)
private def box30328_22_gram520_left : Option (Grid 12) := box30328_22_gram520_leftRows.map Grid.ofRows
private theorem box30328_22_gram520_left_eq : splitChild? row30328Orientation.signs box30328_22_gram520_run32 0 0 0 7 (128174959840615) false = box30328_22_gram520_left := by decide +kernel

private def box30328_22_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram520_run32 0 0 0 7 (128174959840615) true).map Grid.toRows)
private def box30328_22_gram520_right : Option (Grid 12) := box30328_22_gram520_rightRows.map Grid.ofRows
private theorem box30328_22_gram520_right_eq : splitChild? row30328Orientation.signs box30328_22_gram520_run32 0 0 0 7 (128174959840615) true = box30328_22_gram520_right := by decide +kernel

private def box30328_22_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram520_left.bind (run row30328Orientation.signs 32 0x8752873232a07260763063b882b6607386538253a3726372a0726072653263b853a7a2b5b2758673b3a072a032a06370531063b8a2b58675b275876582a3a8536572a372a0726072b3a072a032a03170823071305310))).map Grid.toRows)
private def box30328_22_gram521_run0 : Option (Grid 12) := box30328_22_gram521_run0Rows.map Grid.ofRows
private theorem box30328_22_gram521_run0_eq : (box30328_22_gram520_left.bind (run row30328Orientation.signs 32 0x8752873232a07260763063b882b6607386538253a3726372a0726072653263b853a7a2b5b2758673b3a072a032a06370531063b8a2b58675b275876582a3a8536572a372a0726072b3a072a032a03170823071305310)) = box30328_22_gram521_run0 := by decide +kernel

private def box30328_22_gram521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram521_run0.bind (run row30328Orientation.signs 11 0x8752873232a07260763063b882b6607386538253a372))).map Grid.toRows)
private def box30328_22_gram521_run32 : Option (Grid 12) := box30328_22_gram521_run32Rows.map Grid.ofRows
private theorem box30328_22_gram521_run32_eq : (box30328_22_gram521_run0.bind (run row30328Orientation.signs 11 0x8752873232a07260763063b882b6607386538253a372)) = box30328_22_gram521_run32 := by decide +kernel

private theorem box30328_22_gram521_run : box30328_22_gram520_left.bind (run row30328Orientation.signs 43 0x8752873232a07260763063b882b6607386538253a3726372a0726072653263b853a7a2b5b2758673b3a072a032a06370531063b8a2b58675b275876582a3a8536572a372a0726072b3a072a032a03170823071305310) = box30328_22_gram521_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x8752873232a07260763063b882b6607386538253a3726372a0726072653263b853a7a2b5b2758673b3a072a032a06370531063b8a2b58675b275876582a3a8536572a372a0726072b3a072a032a03170823071305310 box30328_22_gram521_run0_eq (box30328_22_gram521_run32_eq)

def box30328_22_gram521 : Tree 12 := .close 43 0x8752873232a07260763063b882b6607386538253a3726372a0726072653263b853a7a2b5b2758673b3a072a032a06370531063b8a2b58675b275876582a3a8536572a372a0726072b3a072a032a03170823071305310
private theorem box30328_22_gram521_checked : box30328_22_gram521.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram520_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram521_run (by decide +kernel)

private def box30328_22_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram520_right.bind (run row30328Orientation.signs 32 0x80656583807360736372876260527632653287b086b086a072a032a0531063b853a782b680b6a2b5b275807382536572a372a072b052605287b086a0b3a072a032a031708230531053b7b2a7a0b571a5b0a5a0738073a853a6726572a372a17231726072b3a032a0723071305310))).map Grid.toRows)
private def box30328_22_gram522_run0 : Option (Grid 12) := box30328_22_gram522_run0Rows.map Grid.ofRows
private theorem box30328_22_gram522_run0_eq : (box30328_22_gram520_right.bind (run row30328Orientation.signs 32 0x80656583807360736372876260527632653287b086b086a072a032a0531063b853a782b680b6a2b5b275807382536572a372a072b052605287b086a0b3a072a032a031708230531053b7b2a7a0b571a5b0a5a0738073a853a6726572a372a17231726072b3a032a0723071305310)) = box30328_22_gram522_run0 := by decide +kernel

private def box30328_22_gram522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram522_run0.bind (run row30328Orientation.signs 23 0x80656583807360736372876260527632653287b086b086a072a032a0531063b853a782b680b6a2b5b27580738253))).map Grid.toRows)
private def box30328_22_gram522_run32 : Option (Grid 12) := box30328_22_gram522_run32Rows.map Grid.ofRows
private theorem box30328_22_gram522_run32_eq : (box30328_22_gram522_run0.bind (run row30328Orientation.signs 23 0x80656583807360736372876260527632653287b086b086a072a032a0531063b853a782b680b6a2b5b27580738253)) = box30328_22_gram522_run32 := by decide +kernel

private theorem box30328_22_gram522_run : box30328_22_gram520_right.bind (run row30328Orientation.signs 55 0x80656583807360736372876260527632653287b086b086a072a032a0531063b853a782b680b6a2b5b275807382536572a372a072b052605287b086a0b3a072a032a031708230531053b7b2a7a0b571a5b0a5a0738073a853a6726572a372a17231726072b3a032a0723071305310) = box30328_22_gram522_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x80656583807360736372876260527632653287b086b086a072a032a0531063b853a782b680b6a2b5b275807382536572a372a072b052605287b086a0b3a072a032a031708230531053b7b2a7a0b571a5b0a5a0738073a853a6726572a372a17231726072b3a032a0723071305310 box30328_22_gram522_run0_eq (box30328_22_gram522_run32_eq)

def box30328_22_gram522 : Tree 12 := .close 55 0x80656583807360736372876260527632653287b086b086a072a032a0531063b853a782b680b6a2b5b275807382536572a372a072b052605287b086a0b3a072a032a031708230531053b7b2a7a0b571a5b0a5a0738073a853a6726572a372a17231726072b3a032a0723071305310
private theorem box30328_22_gram522_checked : box30328_22_gram522.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram520_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram522_run (by decide +kernel)

def box30328_22_gram520 : Tree 12 := .split 59 0xa3b753b771a53172a1b0b3a072a032a07130a3b7a2b5b1a571a53172a1b0b3a0b2a032a0a3b7a2b5a0b5b1a571a5b052a1b0b3a0b2a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5b0a5a372b052b2a072a032a0a2b5a0b5a372b052b2a0a0b5b0a5b052b2a072a0b052b210a0b5b0a5b0522150 0 7 (128174959840615) box30328_22_gram521 box30328_22_gram522
private theorem box30328_22_gram520_checked : box30328_22_gram520.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram516_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram520_run box30328_22_gram520_left_eq box30328_22_gram520_right_eq box30328_22_gram521_checked box30328_22_gram522_checked

def box30328_22_gram516 : Tree 12 := .split 5 0xa8b765a7b3a787b5ba75 0 5 (150992513048507) box30328_22_gram517 box30328_22_gram520
private theorem box30328_22_gram516_checked : box30328_22_gram516.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram510_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram516_run box30328_22_gram516_left_eq box30328_22_gram516_right_eq box30328_22_gram517_checked box30328_22_gram520_checked

def box30328_22_gram510 : Tree 12 := .split 2 0x63723270 5 7 (-145365376474197) box30328_22_gram511 box30328_22_gram516
private theorem box30328_22_gram510_checked : box30328_22_gram510.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram509_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram510_run box30328_22_gram510_left_eq box30328_22_gram510_right_eq box30328_22_gram511_checked box30328_22_gram516_checked

private def box30328_22_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram509_right.bind (run row30328Orientation.signs 13 0xb0766572a0726052a85072a6a0738073a6726572637232707230))).map Grid.toRows)
private def box30328_22_gram523_run0 : Option (Grid 12) := box30328_22_gram523_run0Rows.map Grid.ofRows
private theorem box30328_22_gram523_run0_eq : (box30328_22_gram509_right.bind (run row30328Orientation.signs 13 0xb0766572a0726052a85072a6a0738073a6726572637232707230)) = box30328_22_gram523_run0 := by decide +kernel

private theorem box30328_22_gram523_run : box30328_22_gram509_right.bind (run row30328Orientation.signs 13 0xb0766572a0726052a85072a6a0738073a6726572637232707230) = box30328_22_gram523_run0 :=
  box30328_22_gram523_run0_eq

private def box30328_22_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram523_run0 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram523_left : Option (Grid 12) := box30328_22_gram523_leftRows.map Grid.ofRows
private theorem box30328_22_gram523_left_eq : splitChild? row30328Orientation.signs box30328_22_gram523_run0 0 0 5 7 (-145365376474197) false = box30328_22_gram523_left := by decide +kernel

private def box30328_22_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram523_run0 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram523_right : Option (Grid 12) := box30328_22_gram523_rightRows.map Grid.ofRows
private theorem box30328_22_gram523_right_eq : splitChild? row30328Orientation.signs box30328_22_gram523_run0 0 0 5 7 (-145365376474197) true = box30328_22_gram523_right := by decide +kernel

private def box30328_22_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram523_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_22_gram524_run0 : Option (Grid 12) := box30328_22_gram524_run0Rows.map Grid.ofRows
private theorem box30328_22_gram524_run0_eq : (box30328_22_gram523_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_22_gram524_run0 := by decide +kernel

private theorem box30328_22_gram524_run : box30328_22_gram523_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_22_gram524_run0 :=
  box30328_22_gram524_run0_eq

def box30328_22_gram524 : Tree 12 := .close 1 0x7150
private theorem box30328_22_gram524_checked : box30328_22_gram524.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram523_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram524_run (by decide +kernel)

private def box30328_22_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram523_right.bind (run row30328Orientation.signs 32 0x80b6b086807360738052605287b086b086a08250823063b882b680b6b376a0b5b0a580736572b052605287b086a0b2a072a06370a8b7b3a7b2a7b0a787b5a0b5b0a5ba75a6726572605272a0))).map Grid.toRows)
private def box30328_22_gram525_run0 : Option (Grid 12) := box30328_22_gram525_run0Rows.map Grid.ofRows
private theorem box30328_22_gram525_run0_eq : (box30328_22_gram523_right.bind (run row30328Orientation.signs 32 0x80b6b086807360738052605287b086b086a08250823063b882b680b6b376a0b5b0a580736572b052605287b086a0b2a072a06370a8b7b3a7b2a7b0a787b5a0b5b0a5ba75a6726572605272a0)) = box30328_22_gram525_run0 := by decide +kernel

private def box30328_22_gram525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram525_run0.bind (run row30328Orientation.signs 6 0x80b6b0868073607380526052))).map Grid.toRows)
private def box30328_22_gram525_run32 : Option (Grid 12) := box30328_22_gram525_run32Rows.map Grid.ofRows
private theorem box30328_22_gram525_run32_eq : (box30328_22_gram525_run0.bind (run row30328Orientation.signs 6 0x80b6b0868073607380526052)) = box30328_22_gram525_run32 := by decide +kernel

private theorem box30328_22_gram525_run : box30328_22_gram523_right.bind (run row30328Orientation.signs 38 0x80b6b086807360738052605287b086b086a08250823063b882b680b6b376a0b5b0a580736572b052605287b086a0b2a072a06370a8b7b3a7b2a7b0a787b5a0b5b0a5ba75a6726572605272a0) = box30328_22_gram525_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x80b6b086807360738052605287b086b086a08250823063b882b680b6b376a0b5b0a580736572b052605287b086a0b2a072a06370a8b7b3a7b2a7b0a787b5a0b5b0a5ba75a6726572605272a0 box30328_22_gram525_run0_eq (box30328_22_gram525_run32_eq)

def box30328_22_gram525 : Tree 12 := .close 38 0x80b6b086807360738052605287b086b086a08250823063b882b680b6b376a0b5b0a580736572b052605287b086a0b2a072a06370a8b7b3a7b2a7b0a787b5a0b5b0a5ba75a6726572605272a0
private theorem box30328_22_gram525_checked : box30328_22_gram525.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram523_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram525_run (by decide +kernel)

def box30328_22_gram523 : Tree 12 := .split 13 0xb0766572a0726052a85072a6a0738073a6726572637232707230 5 7 (-145365376474197) box30328_22_gram524 box30328_22_gram525
private theorem box30328_22_gram523_checked : box30328_22_gram523.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram509_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram523_run box30328_22_gram523_left_eq box30328_22_gram523_right_eq box30328_22_gram524_checked box30328_22_gram525_checked

def box30328_22_gram509 : Tree 12 := .split 0 0x0 0 7 (139583736444561) box30328_22_gram510 box30328_22_gram523
theorem box30328_22_gram509_checked : box30328_22_gram509.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram489_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram509_run box30328_22_gram509_left_eq box30328_22_gram509_right_eq box30328_22_gram510_checked box30328_22_gram523_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
