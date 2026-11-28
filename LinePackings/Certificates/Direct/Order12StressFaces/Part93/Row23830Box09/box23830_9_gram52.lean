module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box09.Bounds

/-! # Gram checks for row 23830 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram0_right.bind (run row23830Orientation.signs 8 0x50212130321021532130321021533210))).map Grid.toRows)
private def box23830_9_gram52_run0 : Option (Grid 12) := box23830_9_gram52_run0Rows.map Grid.ofRows
private theorem box23830_9_gram52_run0_eq : (box23830_9_gram0_right.bind (run row23830Orientation.signs 8 0x50212130321021532130321021533210)) = box23830_9_gram52_run0 := by decide +kernel

private theorem box23830_9_gram52_run : box23830_9_gram0_right.bind (run row23830Orientation.signs 8 0x50212130321021532130321021533210) = box23830_9_gram52_run0 :=
  box23830_9_gram52_run0_eq

private def box23830_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram52_run0 0 0 1 11 (158467059396349) false).map Grid.toRows)
private def box23830_9_gram52_left : Option (Grid 12) := box23830_9_gram52_leftRows.map Grid.ofRows
private theorem box23830_9_gram52_left_eq : splitChild? row23830Orientation.signs box23830_9_gram52_run0 0 0 1 11 (158467059396349) false = box23830_9_gram52_left := by decide +kernel

private def box23830_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram52_run0 0 0 1 11 (158467059396349) true).map Grid.toRows)
private def box23830_9_gram52_right : Option (Grid 12) := box23830_9_gram52_rightRows.map Grid.ofRows
private theorem box23830_9_gram52_right_eq : splitChild? row23830Orientation.signs box23830_9_gram52_run0 0 0 1 11 (158467059396349) true = box23830_9_gram52_right := by decide +kernel

private theorem box23830_9_gram53_run : box23830_9_gram52_left.bind (run row23830Orientation.signs 0 0x0) = box23830_9_gram52_left :=
  run_from_zero row23830Orientation.signs 0 box23830_9_gram52_left

private def box23830_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram52_left 0 0 0 5 (164496330723980) false).map Grid.toRows)
private def box23830_9_gram53_left : Option (Grid 12) := box23830_9_gram53_leftRows.map Grid.ofRows
private theorem box23830_9_gram53_left_eq : splitChild? row23830Orientation.signs box23830_9_gram52_left 0 0 0 5 (164496330723980) false = box23830_9_gram53_left := by decide +kernel

private def box23830_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram52_left 0 0 0 5 (164496330723980) true).map Grid.toRows)
private def box23830_9_gram53_right : Option (Grid 12) := box23830_9_gram53_rightRows.map Grid.ofRows
private theorem box23830_9_gram53_right_eq : splitChild? row23830Orientation.signs box23830_9_gram52_left 0 0 0 5 (164496330723980) true = box23830_9_gram53_right := by decide +kernel

private def box23830_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram53_left.bind (run row23830Orientation.signs 19 0x5021215021303251502121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23830_9_gram54_run0 : Option (Grid 12) := box23830_9_gram54_run0Rows.map Grid.ofRows
private theorem box23830_9_gram54_run0_eq : (box23830_9_gram53_left.bind (run row23830Orientation.signs 19 0x5021215021303251502121502130532032105021215021303210502121502130321050212150)) = box23830_9_gram54_run0 := by decide +kernel

private theorem box23830_9_gram54_run : box23830_9_gram53_left.bind (run row23830Orientation.signs 19 0x5021215021303251502121502130532032105021215021303210502121502130321050212150) = box23830_9_gram54_run0 :=
  box23830_9_gram54_run0_eq

def box23830_9_gram54 : Tree 12 := .close 19 0x5021215021303251502121502130532032105021215021303210502121502130321050212150
private theorem box23830_9_gram54_checked : box23830_9_gram54.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram53_left = true :=
  Tree.checkToFrom_close_eq box23830_9_gram54_run (by decide +kernel)

private theorem box23830_9_gram55_run : box23830_9_gram53_right.bind (run row23830Orientation.signs 0 0x0) = box23830_9_gram53_right :=
  run_from_zero row23830Orientation.signs 0 box23830_9_gram53_right

private def box23830_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram53_right 0 0 1 11 (135942117307276) false).map Grid.toRows)
private def box23830_9_gram55_left : Option (Grid 12) := box23830_9_gram55_leftRows.map Grid.ofRows
private theorem box23830_9_gram55_left_eq : splitChild? row23830Orientation.signs box23830_9_gram53_right 0 0 1 11 (135942117307276) false = box23830_9_gram55_left := by decide +kernel

private def box23830_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram53_right 0 0 1 11 (135942117307276) true).map Grid.toRows)
private def box23830_9_gram55_right : Option (Grid 12) := box23830_9_gram55_rightRows.map Grid.ofRows
private theorem box23830_9_gram55_right_eq : splitChild? row23830Orientation.signs box23830_9_gram53_right 0 0 1 11 (135942117307276) true = box23830_9_gram55_right := by decide +kernel

private theorem box23830_9_gram56_run : box23830_9_gram55_left.bind (run row23830Orientation.signs 0 0x0) = box23830_9_gram55_left :=
  run_from_zero row23830Orientation.signs 0 box23830_9_gram55_left

private def box23830_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram55_left 0 0 0 5 (185989286465910) false).map Grid.toRows)
private def box23830_9_gram56_left : Option (Grid 12) := box23830_9_gram56_leftRows.map Grid.ofRows
private theorem box23830_9_gram56_left_eq : splitChild? row23830Orientation.signs box23830_9_gram55_left 0 0 0 5 (185989286465910) false = box23830_9_gram56_left := by decide +kernel

private def box23830_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram55_left 0 0 0 5 (185989286465910) true).map Grid.toRows)
private def box23830_9_gram56_right : Option (Grid 12) := box23830_9_gram56_rightRows.map Grid.ofRows
private theorem box23830_9_gram56_right_eq : splitChild? row23830Orientation.signs box23830_9_gram55_left 0 0 0 5 (185989286465910) true = box23830_9_gram56_right := by decide +kernel

private def box23830_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram56_left.bind (run row23830Orientation.signs 4 0x7385703232505310))).map Grid.toRows)
private def box23830_9_gram57_run0 : Option (Grid 12) := box23830_9_gram57_run0Rows.map Grid.ofRows
private theorem box23830_9_gram57_run0_eq : (box23830_9_gram56_left.bind (run row23830Orientation.signs 4 0x7385703232505310)) = box23830_9_gram57_run0 := by decide +kernel

private theorem box23830_9_gram57_run : box23830_9_gram56_left.bind (run row23830Orientation.signs 4 0x7385703232505310) = box23830_9_gram57_run0 :=
  box23830_9_gram57_run0_eq

private def box23830_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram57_run0 0 0 1 11 (124679646262740) false).map Grid.toRows)
private def box23830_9_gram57_left : Option (Grid 12) := box23830_9_gram57_leftRows.map Grid.ofRows
private theorem box23830_9_gram57_left_eq : splitChild? row23830Orientation.signs box23830_9_gram57_run0 0 0 1 11 (124679646262740) false = box23830_9_gram57_left := by decide +kernel

private def box23830_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram57_run0 0 0 1 11 (124679646262740) true).map Grid.toRows)
private def box23830_9_gram57_right : Option (Grid 12) := box23830_9_gram57_rightRows.map Grid.ofRows
private theorem box23830_9_gram57_right_eq : splitChild? row23830Orientation.signs box23830_9_gram57_run0 0 0 1 11 (124679646262740) true = box23830_9_gram57_right := by decide +kernel

private def box23830_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram57_left.bind (run row23830Orientation.signs 7 0xa394435142514051b69054b1b051))).map Grid.toRows)
private def box23830_9_gram58_run0 : Option (Grid 12) := box23830_9_gram58_run0Rows.map Grid.ofRows
private theorem box23830_9_gram58_run0_eq : (box23830_9_gram57_left.bind (run row23830Orientation.signs 7 0xa394435142514051b69054b1b051)) = box23830_9_gram58_run0 := by decide +kernel

private theorem box23830_9_gram58_run : box23830_9_gram57_left.bind (run row23830Orientation.signs 7 0xa394435142514051b69054b1b051) = box23830_9_gram58_run0 :=
  box23830_9_gram58_run0_eq

private def box23830_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram58_run0 0 0 0 5 (175242808594945) false).map Grid.toRows)
private def box23830_9_gram58_left : Option (Grid 12) := box23830_9_gram58_leftRows.map Grid.ofRows
private theorem box23830_9_gram58_left_eq : splitChild? row23830Orientation.signs box23830_9_gram58_run0 0 0 0 5 (175242808594945) false = box23830_9_gram58_left := by decide +kernel

private def box23830_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram58_run0 0 0 0 5 (175242808594945) true).map Grid.toRows)
private def box23830_9_gram58_right : Option (Grid 12) := box23830_9_gram58_rightRows.map Grid.ofRows
private theorem box23830_9_gram58_right_eq : splitChild? row23830Orientation.signs box23830_9_gram58_run0 0 0 0 5 (175242808594945) true = box23830_9_gram58_right := by decide +kernel

private def box23830_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram58_left.bind (run row23830Orientation.signs 32 0x60a4a094a072a2b1a091a961b251a04164b0b690ba4021303210ba94a194a16461b260b2a072b25194b064b091b061b0b690213032107053a243a3724351b05140514250325021505310))).map Grid.toRows)
private def box23830_9_gram59_run0 : Option (Grid 12) := box23830_9_gram59_run0Rows.map Grid.ofRows
private theorem box23830_9_gram59_run0_eq : (box23830_9_gram58_left.bind (run row23830Orientation.signs 32 0x60a4a094a072a2b1a091a961b251a04164b0b690ba4021303210ba94a194a16461b260b2a072b25194b064b091b061b0b690213032107053a243a3724351b05140514250325021505310)) = box23830_9_gram59_run0 := by decide +kernel

private def box23830_9_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram59_run0.bind (run row23830Orientation.signs 5 0x60a4a094a072a2b1a091))).map Grid.toRows)
private def box23830_9_gram59_run32 : Option (Grid 12) := box23830_9_gram59_run32Rows.map Grid.ofRows
private theorem box23830_9_gram59_run32_eq : (box23830_9_gram59_run0.bind (run row23830Orientation.signs 5 0x60a4a094a072a2b1a091)) = box23830_9_gram59_run32 := by decide +kernel

private theorem box23830_9_gram59_run : box23830_9_gram58_left.bind (run row23830Orientation.signs 37 0x60a4a094a072a2b1a091a961b251a04164b0b690ba4021303210ba94a194a16461b260b2a072b25194b064b091b061b0b690213032107053a243a3724351b05140514250325021505310) = box23830_9_gram59_run32 :=
  run_from_eq row23830Orientation.signs 32 5 0x60a4a094a072a2b1a091a961b251a04164b0b690ba4021303210ba94a194a16461b260b2a072b25194b064b091b061b0b690213032107053a243a3724351b05140514250325021505310 box23830_9_gram59_run0_eq (box23830_9_gram59_run32_eq)

def box23830_9_gram59 : Tree 12 := .close 37 0x60a4a094a072a2b1a091a961b251a04164b0b690ba4021303210ba94a194a16461b260b2a072b25194b064b091b061b0b690213032107053a243a3724351b05140514250325021505310
private theorem box23830_9_gram59_checked : box23830_9_gram59.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram58_left = true :=
  Tree.checkToFrom_close_eq box23830_9_gram59_run (by decide +kernel)

private def box23830_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram58_right.bind (run row23830Orientation.signs 14 0x94a6a940a0727053a243a37294b064b032104351b051425021505310))).map Grid.toRows)
private def box23830_9_gram60_run0 : Option (Grid 12) := box23830_9_gram60_run0Rows.map Grid.ofRows
private theorem box23830_9_gram60_run0_eq : (box23830_9_gram58_right.bind (run row23830Orientation.signs 14 0x94a6a940a0727053a243a37294b064b032104351b051425021505310)) = box23830_9_gram60_run0 := by decide +kernel

private theorem box23830_9_gram60_run : box23830_9_gram58_right.bind (run row23830Orientation.signs 14 0x94a6a940a0727053a243a37294b064b032104351b051425021505310) = box23830_9_gram60_run0 :=
  box23830_9_gram60_run0_eq

def box23830_9_gram60 : Tree 12 := .close 14 0x94a6a940a0727053a243a37294b064b032104351b051425021505310
private theorem box23830_9_gram60_checked : box23830_9_gram60.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram58_right = true :=
  Tree.checkToFrom_close_eq box23830_9_gram60_run (by decide +kernel)

def box23830_9_gram58 : Tree 12 := .split 7 0xa394435142514051b69054b1b051 0 5 (175242808594945) box23830_9_gram59 box23830_9_gram60
private theorem box23830_9_gram58_checked : box23830_9_gram58.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram57_left = true :=
  Tree.checkToFrom_split_eq box23830_9_gram58_run box23830_9_gram58_left_eq box23830_9_gram58_right_eq box23830_9_gram59_checked box23830_9_gram60_checked

private def box23830_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram57_right.bind (run row23830Orientation.signs 7 0xa394435142514051b69054b1b051))).map Grid.toRows)
private def box23830_9_gram61_run0 : Option (Grid 12) := box23830_9_gram61_run0Rows.map Grid.ofRows
private theorem box23830_9_gram61_run0_eq : (box23830_9_gram57_right.bind (run row23830Orientation.signs 7 0xa394435142514051b69054b1b051)) = box23830_9_gram61_run0 := by decide +kernel

private theorem box23830_9_gram61_run : box23830_9_gram57_right.bind (run row23830Orientation.signs 7 0xa394435142514051b69054b1b051) = box23830_9_gram61_run0 :=
  box23830_9_gram61_run0_eq

private def box23830_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram61_run0 0 0 0 5 (175242808594945) false).map Grid.toRows)
private def box23830_9_gram61_left : Option (Grid 12) := box23830_9_gram61_leftRows.map Grid.ofRows
private theorem box23830_9_gram61_left_eq : splitChild? row23830Orientation.signs box23830_9_gram61_run0 0 0 0 5 (175242808594945) false = box23830_9_gram61_left := by decide +kernel

private def box23830_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram61_run0 0 0 0 5 (175242808594945) true).map Grid.toRows)
private def box23830_9_gram61_right : Option (Grid 12) := box23830_9_gram61_rightRows.map Grid.ofRows
private theorem box23830_9_gram61_right_eq : splitChild? row23830Orientation.signs box23830_9_gram61_run0 0 0 0 5 (175242808594945) true = box23830_9_gram61_right := by decide +kernel

private def box23830_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram61_left.bind (run row23830Orientation.signs 29 0x60a4a072a091a961a04164b0b69091b5a1647053a24361b260b2a372425164b061b0b69043902130321090b14351b251b0514051215095405310))).map Grid.toRows)
private def box23830_9_gram62_run0 : Option (Grid 12) := box23830_9_gram62_run0Rows.map Grid.ofRows
private theorem box23830_9_gram62_run0_eq : (box23830_9_gram61_left.bind (run row23830Orientation.signs 29 0x60a4a072a091a961a04164b0b69091b5a1647053a24361b260b2a372425164b061b0b69043902130321090b14351b251b0514051215095405310)) = box23830_9_gram62_run0 := by decide +kernel

private theorem box23830_9_gram62_run : box23830_9_gram61_left.bind (run row23830Orientation.signs 29 0x60a4a072a091a961a04164b0b69091b5a1647053a24361b260b2a372425164b061b0b69043902130321090b14351b251b0514051215095405310) = box23830_9_gram62_run0 :=
  box23830_9_gram62_run0_eq

def box23830_9_gram62 : Tree 12 := .close 29 0x60a4a072a091a961a04164b0b69091b5a1647053a24361b260b2a372425164b061b0b69043902130321090b14351b251b0514051215095405310
private theorem box23830_9_gram62_checked : box23830_9_gram62.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram61_left = true :=
  Tree.checkToFrom_close_eq box23830_9_gram62_run (by decide +kernel)

private def box23830_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram61_right.bind (run row23830Orientation.signs 32 0x60a4a094a964a072a091a041649094a6a296a194a964a16464b061b0b690a9409240a24360b2a372a07294b091b032107385b25342537053a243a372b3514351b05140514250325021505310))).map Grid.toRows)
private def box23830_9_gram63_run0 : Option (Grid 12) := box23830_9_gram63_run0Rows.map Grid.ofRows
private theorem box23830_9_gram63_run0_eq : (box23830_9_gram61_right.bind (run row23830Orientation.signs 32 0x60a4a094a964a072a091a041649094a6a296a194a964a16464b061b0b690a9409240a24360b2a372a07294b091b032107385b25342537053a243a372b3514351b05140514250325021505310)) = box23830_9_gram63_run0 := by decide +kernel

private def box23830_9_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram63_run0.bind (run row23830Orientation.signs 6 0x60a4a094a964a072a091a041))).map Grid.toRows)
private def box23830_9_gram63_run32 : Option (Grid 12) := box23830_9_gram63_run32Rows.map Grid.ofRows
private theorem box23830_9_gram63_run32_eq : (box23830_9_gram63_run0.bind (run row23830Orientation.signs 6 0x60a4a094a964a072a091a041)) = box23830_9_gram63_run32 := by decide +kernel

private theorem box23830_9_gram63_run : box23830_9_gram61_right.bind (run row23830Orientation.signs 38 0x60a4a094a964a072a091a041649094a6a296a194a964a16464b061b0b690a9409240a24360b2a372a07294b091b032107385b25342537053a243a372b3514351b05140514250325021505310) = box23830_9_gram63_run32 :=
  run_from_eq row23830Orientation.signs 32 6 0x60a4a094a964a072a091a041649094a6a296a194a964a16464b061b0b690a9409240a24360b2a372a07294b091b032107385b25342537053a243a372b3514351b05140514250325021505310 box23830_9_gram63_run0_eq (box23830_9_gram63_run32_eq)

def box23830_9_gram63 : Tree 12 := .close 38 0x60a4a094a964a072a091a041649094a6a296a194a964a16464b061b0b690a9409240a24360b2a372a07294b091b032107385b25342537053a243a372b3514351b05140514250325021505310
private theorem box23830_9_gram63_checked : box23830_9_gram63.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram61_right = true :=
  Tree.checkToFrom_close_eq box23830_9_gram63_run (by decide +kernel)

def box23830_9_gram61 : Tree 12 := .split 7 0xa394435142514051b69054b1b051 0 5 (175242808594945) box23830_9_gram62 box23830_9_gram63
private theorem box23830_9_gram61_checked : box23830_9_gram61.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram57_right = true :=
  Tree.checkToFrom_split_eq box23830_9_gram61_run box23830_9_gram61_left_eq box23830_9_gram61_right_eq box23830_9_gram62_checked box23830_9_gram63_checked

def box23830_9_gram57 : Tree 12 := .split 4 0x7385703232505310 1 11 (124679646262740) box23830_9_gram58 box23830_9_gram61
private theorem box23830_9_gram57_checked : box23830_9_gram57.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram56_left = true :=
  Tree.checkToFrom_split_eq box23830_9_gram57_run box23830_9_gram57_left_eq box23830_9_gram57_right_eq box23830_9_gram58_checked box23830_9_gram61_checked

private def box23830_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram56_right.bind (run row23830Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23830_9_gram64_run0 : Option (Grid 12) := box23830_9_gram64_run0Rows.map Grid.ofRows
private theorem box23830_9_gram64_run0_eq : (box23830_9_gram56_right.bind (run row23830Orientation.signs 1 0x5310)) = box23830_9_gram64_run0 := by decide +kernel

private theorem box23830_9_gram64_run : box23830_9_gram56_right.bind (run row23830Orientation.signs 1 0x5310) = box23830_9_gram64_run0 :=
  box23830_9_gram64_run0_eq

private def box23830_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram64_run0 0 0 1 11 (124679646262740) false).map Grid.toRows)
private def box23830_9_gram64_left : Option (Grid 12) := box23830_9_gram64_leftRows.map Grid.ofRows
private theorem box23830_9_gram64_left_eq : splitChild? row23830Orientation.signs box23830_9_gram64_run0 0 0 1 11 (124679646262740) false = box23830_9_gram64_left := by decide +kernel

private def box23830_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram64_run0 0 0 1 11 (124679646262740) true).map Grid.toRows)
private def box23830_9_gram64_right : Option (Grid 12) := box23830_9_gram64_rightRows.map Grid.ofRows
private theorem box23830_9_gram64_right_eq : splitChild? row23830Orientation.signs box23830_9_gram64_run0 0 0 1 11 (124679646262740) true = box23830_9_gram64_right := by decide +kernel

private def box23830_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram64_left.bind (run row23830Orientation.signs 4 0x405198b354b1b351))).map Grid.toRows)
private def box23830_9_gram65_run0 : Option (Grid 12) := box23830_9_gram65_run0Rows.map Grid.ofRows
private theorem box23830_9_gram65_run0_eq : (box23830_9_gram64_left.bind (run row23830Orientation.signs 4 0x405198b354b1b351)) = box23830_9_gram65_run0 := by decide +kernel

private theorem box23830_9_gram65_run : box23830_9_gram64_left.bind (run row23830Orientation.signs 4 0x405198b354b1b351) = box23830_9_gram65_run0 :=
  box23830_9_gram65_run0_eq

private def box23830_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram65_run0 0 0 0 5 (196735764336875) false).map Grid.toRows)
private def box23830_9_gram65_left : Option (Grid 12) := box23830_9_gram65_leftRows.map Grid.ofRows
private theorem box23830_9_gram65_left_eq : splitChild? row23830Orientation.signs box23830_9_gram65_run0 0 0 0 5 (196735764336875) false = box23830_9_gram65_left := by decide +kernel

private def box23830_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram65_run0 0 0 0 5 (196735764336875) true).map Grid.toRows)
private def box23830_9_gram65_right : Option (Grid 12) := box23830_9_gram65_rightRows.map Grid.ofRows
private theorem box23830_9_gram65_right_eq : splitChild? row23830Orientation.signs box23830_9_gram65_run0 0 0 0 5 (196735764336875) true = box23830_9_gram65_right := by decide +kernel

private def box23830_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram65_left.bind (run row23830Orientation.signs 32 0x94a6a94094a6a072a940a296a072a940a243a372a072a243a3729283825342537053a243a37294b064b0b69032107385a394703243514251b0514051325021505310))).map Grid.toRows)
private def box23830_9_gram66_run0 : Option (Grid 12) := box23830_9_gram66_run0Rows.map Grid.ofRows
private theorem box23830_9_gram66_run0_eq : (box23830_9_gram65_left.bind (run row23830Orientation.signs 32 0x94a6a94094a6a072a940a296a072a940a243a372a072a243a3729283825342537053a243a37294b064b0b69032107385a394703243514251b0514051325021505310)) = box23830_9_gram66_run0 := by decide +kernel

private def box23830_9_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram66_run0.bind (run row23830Orientation.signs 1 0x94a6))).map Grid.toRows)
private def box23830_9_gram66_run32 : Option (Grid 12) := box23830_9_gram66_run32Rows.map Grid.ofRows
private theorem box23830_9_gram66_run32_eq : (box23830_9_gram66_run0.bind (run row23830Orientation.signs 1 0x94a6)) = box23830_9_gram66_run32 := by decide +kernel

private theorem box23830_9_gram66_run : box23830_9_gram65_left.bind (run row23830Orientation.signs 33 0x94a6a94094a6a072a940a296a072a940a243a372a072a243a3729283825342537053a243a37294b064b0b69032107385a394703243514251b0514051325021505310) = box23830_9_gram66_run32 :=
  run_from_eq row23830Orientation.signs 32 1 0x94a6a94094a6a072a940a296a072a940a243a372a072a243a3729283825342537053a243a37294b064b0b69032107385a394703243514251b0514051325021505310 box23830_9_gram66_run0_eq (box23830_9_gram66_run32_eq)

def box23830_9_gram66 : Tree 12 := .close 33 0x94a6a94094a6a072a940a296a072a940a243a372a072a243a3729283825342537053a243a37294b064b0b69032107385a394703243514251b0514051325021505310
private theorem box23830_9_gram66_checked : box23830_9_gram66.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram65_left = true :=
  Tree.checkToFrom_close_eq box23830_9_gram66_run (by decide +kernel)

private def box23830_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram65_right.bind (run row23830Orientation.signs 32 0x94a6a94094a6a072a940a296a0727032a9409240a243a372a0724253a243a372321042532153a243a372703294b064b0b69032107385a39490834253215380534351b051325021505310))).map Grid.toRows)
private def box23830_9_gram67_run0 : Option (Grid 12) := box23830_9_gram67_run0Rows.map Grid.ofRows
private theorem box23830_9_gram67_run0_eq : (box23830_9_gram65_right.bind (run row23830Orientation.signs 32 0x94a6a94094a6a072a940a296a0727032a9409240a243a372a0724253a243a372321042532153a243a372703294b064b0b69032107385a39490834253215380534351b051325021505310)) = box23830_9_gram67_run0 := by decide +kernel

private def box23830_9_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram67_run0.bind (run row23830Orientation.signs 5 0x94a6a94094a6a072a940))).map Grid.toRows)
private def box23830_9_gram67_run32 : Option (Grid 12) := box23830_9_gram67_run32Rows.map Grid.ofRows
private theorem box23830_9_gram67_run32_eq : (box23830_9_gram67_run0.bind (run row23830Orientation.signs 5 0x94a6a94094a6a072a940)) = box23830_9_gram67_run32 := by decide +kernel

private theorem box23830_9_gram67_run : box23830_9_gram65_right.bind (run row23830Orientation.signs 37 0x94a6a94094a6a072a940a296a0727032a9409240a243a372a0724253a243a372321042532153a243a372703294b064b0b69032107385a39490834253215380534351b051325021505310) = box23830_9_gram67_run32 :=
  run_from_eq row23830Orientation.signs 32 5 0x94a6a94094a6a072a940a296a0727032a9409240a243a372a0724253a243a372321042532153a243a372703294b064b0b69032107385a39490834253215380534351b051325021505310 box23830_9_gram67_run0_eq (box23830_9_gram67_run32_eq)

def box23830_9_gram67 : Tree 12 := .close 37 0x94a6a94094a6a072a940a296a0727032a9409240a243a372a0724253a243a372321042532153a243a372703294b064b0b69032107385a39490834253215380534351b051325021505310
private theorem box23830_9_gram67_checked : box23830_9_gram67.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram65_right = true :=
  Tree.checkToFrom_close_eq box23830_9_gram67_run (by decide +kernel)

def box23830_9_gram65 : Tree 12 := .split 4 0x405198b354b1b351 0 5 (196735764336875) box23830_9_gram66 box23830_9_gram67
private theorem box23830_9_gram65_checked : box23830_9_gram65.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram64_left = true :=
  Tree.checkToFrom_split_eq box23830_9_gram65_run box23830_9_gram65_left_eq box23830_9_gram65_right_eq box23830_9_gram66_checked box23830_9_gram67_checked

private def box23830_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram64_right.bind (run row23830Orientation.signs 4 0xa394435198b154b1))).map Grid.toRows)
private def box23830_9_gram68_run0 : Option (Grid 12) := box23830_9_gram68_run0Rows.map Grid.ofRows
private theorem box23830_9_gram68_run0_eq : (box23830_9_gram64_right.bind (run row23830Orientation.signs 4 0xa394435198b154b1)) = box23830_9_gram68_run0 := by decide +kernel

private theorem box23830_9_gram68_run : box23830_9_gram64_right.bind (run row23830Orientation.signs 4 0xa394435198b154b1) = box23830_9_gram68_run0 :=
  box23830_9_gram68_run0_eq

private def box23830_9_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram68_run0 0 0 0 5 (196735764336875) false).map Grid.toRows)
private def box23830_9_gram68_left : Option (Grid 12) := box23830_9_gram68_leftRows.map Grid.ofRows
private theorem box23830_9_gram68_left_eq : splitChild? row23830Orientation.signs box23830_9_gram68_run0 0 0 0 5 (196735764336875) false = box23830_9_gram68_left := by decide +kernel

private def box23830_9_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram68_run0 0 0 0 5 (196735764336875) true).map Grid.toRows)
private def box23830_9_gram68_right : Option (Grid 12) := box23830_9_gram68_rightRows.map Grid.ofRows
private theorem box23830_9_gram68_right_eq : splitChild? row23830Orientation.signs box23830_9_gram68_run0 0 0 0 5 (196735764336875) true = box23830_9_gram68_right := by decide +kernel

private def box23830_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram68_left.bind (run row23830Orientation.signs 21 0x94a66490a940a072a243a37242537053a243a37294b032107385425370324351b0514051325021505310))).map Grid.toRows)
private def box23830_9_gram69_run0 : Option (Grid 12) := box23830_9_gram69_run0Rows.map Grid.ofRows
private theorem box23830_9_gram69_run0_eq : (box23830_9_gram68_left.bind (run row23830Orientation.signs 21 0x94a66490a940a072a243a37242537053a243a37294b032107385425370324351b0514051325021505310)) = box23830_9_gram69_run0 := by decide +kernel

private theorem box23830_9_gram69_run : box23830_9_gram68_left.bind (run row23830Orientation.signs 21 0x94a66490a940a072a243a37242537053a243a37294b032107385425370324351b0514051325021505310) = box23830_9_gram69_run0 :=
  box23830_9_gram69_run0_eq

def box23830_9_gram69 : Tree 12 := .close 21 0x94a66490a940a072a243a37242537053a243a37294b032107385425370324351b0514051325021505310
private theorem box23830_9_gram69_checked : box23830_9_gram69.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram68_left = true :=
  Tree.checkToFrom_close_eq box23830_9_gram69_run (by decide +kernel)

private def box23830_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram68_right.bind (run row23830Orientation.signs 32 0x42a6a2964253a243a3726490a940924094a642a6a07264b0b690a940a24360b2a372a0727032b6906490321042532153a24360b2a372b25194b0b690321073859083b253425321538053b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_9_gram70_run0 : Option (Grid 12) := box23830_9_gram70_run0Rows.map Grid.ofRows
private theorem box23830_9_gram70_run0_eq : (box23830_9_gram68_right.bind (run row23830Orientation.signs 32 0x42a6a2964253a243a3726490a940924094a642a6a07264b0b690a940a24360b2a372a0727032b6906490321042532153a24360b2a372b25194b0b690321073859083b253425321538053b3514351b0514051325021505310)) = box23830_9_gram70_run0 := by decide +kernel

private def box23830_9_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram70_run0.bind (run row23830Orientation.signs 12 0x42a6a2964253a243a3726490a940924094a642a6a07264b0))).map Grid.toRows)
private def box23830_9_gram70_run32 : Option (Grid 12) := box23830_9_gram70_run32Rows.map Grid.ofRows
private theorem box23830_9_gram70_run32_eq : (box23830_9_gram70_run0.bind (run row23830Orientation.signs 12 0x42a6a2964253a243a3726490a940924094a642a6a07264b0)) = box23830_9_gram70_run32 := by decide +kernel

private theorem box23830_9_gram70_run : box23830_9_gram68_right.bind (run row23830Orientation.signs 44 0x42a6a2964253a243a3726490a940924094a642a6a07264b0b690a940a24360b2a372a0727032b6906490321042532153a24360b2a372b25194b0b690321073859083b253425321538053b3514351b0514051325021505310) = box23830_9_gram70_run32 :=
  run_from_eq row23830Orientation.signs 32 12 0x42a6a2964253a243a3726490a940924094a642a6a07264b0b690a940a24360b2a372a0727032b6906490321042532153a24360b2a372b25194b0b690321073859083b253425321538053b3514351b0514051325021505310 box23830_9_gram70_run0_eq (box23830_9_gram70_run32_eq)

def box23830_9_gram70 : Tree 12 := .close 44 0x42a6a2964253a243a3726490a940924094a642a6a07264b0b690a940a24360b2a372a0727032b6906490321042532153a24360b2a372b25194b0b690321073859083b253425321538053b3514351b0514051325021505310
private theorem box23830_9_gram70_checked : box23830_9_gram70.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram68_right = true :=
  Tree.checkToFrom_close_eq box23830_9_gram70_run (by decide +kernel)

def box23830_9_gram68 : Tree 12 := .split 4 0xa394435198b154b1 0 5 (196735764336875) box23830_9_gram69 box23830_9_gram70
private theorem box23830_9_gram68_checked : box23830_9_gram68.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram64_right = true :=
  Tree.checkToFrom_split_eq box23830_9_gram68_run box23830_9_gram68_left_eq box23830_9_gram68_right_eq box23830_9_gram69_checked box23830_9_gram70_checked

def box23830_9_gram64 : Tree 12 := .split 1 0x5310 1 11 (124679646262740) box23830_9_gram65 box23830_9_gram68
private theorem box23830_9_gram64_checked : box23830_9_gram64.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram56_right = true :=
  Tree.checkToFrom_split_eq box23830_9_gram64_run box23830_9_gram64_left_eq box23830_9_gram64_right_eq box23830_9_gram65_checked box23830_9_gram68_checked

def box23830_9_gram56 : Tree 12 := .split 0 0x0 0 5 (185989286465910) box23830_9_gram57 box23830_9_gram64
private theorem box23830_9_gram56_checked : box23830_9_gram56.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram55_left = true :=
  Tree.checkToFrom_split_eq box23830_9_gram56_run box23830_9_gram56_left_eq box23830_9_gram56_right_eq box23830_9_gram57_checked box23830_9_gram64_checked

private def box23830_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram55_right.bind (run row23830Orientation.signs 3 0xa1b498b154b1))).map Grid.toRows)
private def box23830_9_gram71_run0 : Option (Grid 12) := box23830_9_gram71_run0Rows.map Grid.ofRows
private theorem box23830_9_gram71_run0_eq : (box23830_9_gram55_right.bind (run row23830Orientation.signs 3 0xa1b498b154b1)) = box23830_9_gram71_run0 := by decide +kernel

private theorem box23830_9_gram71_run : box23830_9_gram55_right.bind (run row23830Orientation.signs 3 0xa1b498b154b1) = box23830_9_gram71_run0 :=
  box23830_9_gram71_run0_eq

private def box23830_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram71_run0 0 0 0 5 (185989286465910) false).map Grid.toRows)
private def box23830_9_gram71_left : Option (Grid 12) := box23830_9_gram71_leftRows.map Grid.ofRows
private theorem box23830_9_gram71_left_eq : splitChild? row23830Orientation.signs box23830_9_gram71_run0 0 0 0 5 (185989286465910) false = box23830_9_gram71_left := by decide +kernel

private def box23830_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram71_run0 0 0 0 5 (185989286465910) true).map Grid.toRows)
private def box23830_9_gram71_right : Option (Grid 12) := box23830_9_gram71_rightRows.map Grid.ofRows
private theorem box23830_9_gram71_right_eq : splitChild? row23830Orientation.signs box23830_9_gram71_run0 0 0 0 5 (185989286465910) true = box23830_9_gram71_right := by decide +kernel

private def box23830_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram71_left.bind (run row23830Orientation.signs 14 0x7120321021303210213071537053703232107385b051405121505310))).map Grid.toRows)
private def box23830_9_gram72_run0 : Option (Grid 12) := box23830_9_gram72_run0Rows.map Grid.ofRows
private theorem box23830_9_gram72_run0_eq : (box23830_9_gram71_left.bind (run row23830Orientation.signs 14 0x7120321021303210213071537053703232107385b051405121505310)) = box23830_9_gram72_run0 := by decide +kernel

private theorem box23830_9_gram72_run : box23830_9_gram71_left.bind (run row23830Orientation.signs 14 0x7120321021303210213071537053703232107385b051405121505310) = box23830_9_gram72_run0 :=
  box23830_9_gram72_run0_eq

private def box23830_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram72_run0 0 0 1 11 (147204588351812) false).map Grid.toRows)
private def box23830_9_gram72_left : Option (Grid 12) := box23830_9_gram72_leftRows.map Grid.ofRows
private theorem box23830_9_gram72_left_eq : splitChild? row23830Orientation.signs box23830_9_gram72_run0 0 0 1 11 (147204588351812) false = box23830_9_gram72_left := by decide +kernel

private def box23830_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram72_run0 0 0 1 11 (147204588351812) true).map Grid.toRows)
private def box23830_9_gram72_right : Option (Grid 12) := box23830_9_gram72_rightRows.map Grid.ofRows
private theorem box23830_9_gram72_right_eq : splitChild? row23830Orientation.signs box23830_9_gram72_run0 0 0 1 11 (147204588351812) true = box23830_9_gram72_right := by decide +kernel

private def box23830_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram72_left.bind (run row23830Orientation.signs 32 0x60a4a072a2b1a1b4a0b4ba60ba40a072a243a372a27676a4ba94a3947691a0919781a96194b064b042b061b0b690619091b5b0919540742097b891b54253b732a04194b042b064904390954043514251405194b0b25354b190b1b351b051))).map Grid.toRows)
private def box23830_9_gram73_run0 : Option (Grid 12) := box23830_9_gram73_run0Rows.map Grid.ofRows
private theorem box23830_9_gram73_run0_eq : (box23830_9_gram72_left.bind (run row23830Orientation.signs 32 0x60a4a072a2b1a1b4a0b4ba60ba40a072a243a372a27676a4ba94a3947691a0919781a96194b064b042b061b0b690619091b5b0919540742097b891b54253b732a04194b042b064904390954043514251405194b0b25354b190b1b351b051)) = box23830_9_gram73_run0 := by decide +kernel

private def box23830_9_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram73_run0.bind (run row23830Orientation.signs 15 0x60a4a072a2b1a1b4a0b4ba60ba40a072a243a372a27676a4ba94a3947691))).map Grid.toRows)
private def box23830_9_gram73_run32 : Option (Grid 12) := box23830_9_gram73_run32Rows.map Grid.ofRows
private theorem box23830_9_gram73_run32_eq : (box23830_9_gram73_run0.bind (run row23830Orientation.signs 15 0x60a4a072a2b1a1b4a0b4ba60ba40a072a243a372a27676a4ba94a3947691)) = box23830_9_gram73_run32 := by decide +kernel

private theorem box23830_9_gram73_run : box23830_9_gram72_left.bind (run row23830Orientation.signs 47 0x60a4a072a2b1a1b4a0b4ba60ba40a072a243a372a27676a4ba94a3947691a0919781a96194b064b042b061b0b690619091b5b0919540742097b891b54253b732a04194b042b064904390954043514251405194b0b25354b190b1b351b051) = box23830_9_gram73_run32 :=
  run_from_eq row23830Orientation.signs 32 15 0x60a4a072a2b1a1b4a0b4ba60ba40a072a243a372a27676a4ba94a3947691a0919781a96194b064b042b061b0b690619091b5b0919540742097b891b54253b732a04194b042b064904390954043514251405194b0b25354b190b1b351b051 box23830_9_gram73_run0_eq (box23830_9_gram73_run32_eq)

def box23830_9_gram73 : Tree 12 := .close 47 0x60a4a072a2b1a1b4a0b4ba60ba40a072a243a372a27676a4ba94a3947691a0919781a96194b064b042b061b0b690619091b5b0919540742097b891b54253b732a04194b042b064904390954043514251405194b0b25354b190b1b351b051
private theorem box23830_9_gram73_checked : box23830_9_gram73.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram72_left = true :=
  Tree.checkToFrom_close_eq box23830_9_gram73_run (by decide +kernel)

private def box23830_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram72_right.bind (run row23830Orientation.signs 6 0x10b8809390b1b091b05191b0))).map Grid.toRows)
private def box23830_9_gram74_run0 : Option (Grid 12) := box23830_9_gram74_run0Rows.map Grid.ofRows
private theorem box23830_9_gram74_run0_eq : (box23830_9_gram72_right.bind (run row23830Orientation.signs 6 0x10b8809390b1b091b05191b0)) = box23830_9_gram74_run0 := by decide +kernel

private theorem box23830_9_gram74_run : box23830_9_gram72_right.bind (run row23830Orientation.signs 6 0x10b8809390b1b091b05191b0) = box23830_9_gram74_run0 :=
  box23830_9_gram74_run0_eq

def box23830_9_gram74 : Tree 12 := .close 6 0x10b8809390b1b091b05191b0
private theorem box23830_9_gram74_checked : box23830_9_gram74.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram72_right = true :=
  Tree.checkToFrom_close_eq box23830_9_gram74_run (by decide +kernel)

def box23830_9_gram72 : Tree 12 := .split 14 0x7120321021303210213071537053703232107385b051405121505310 1 11 (147204588351812) box23830_9_gram73 box23830_9_gram74
private theorem box23830_9_gram72_checked : box23830_9_gram72.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram71_left = true :=
  Tree.checkToFrom_split_eq box23830_9_gram72_run box23830_9_gram72_left_eq box23830_9_gram72_right_eq box23830_9_gram73_checked box23830_9_gram74_checked

private theorem box23830_9_gram75_run : box23830_9_gram71_right.bind (run row23830Orientation.signs 0 0x0) = box23830_9_gram71_right :=
  run_from_zero row23830Orientation.signs 0 box23830_9_gram71_right

private def box23830_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram71_right 0 0 1 11 (147204588351812) false).map Grid.toRows)
private def box23830_9_gram75_left : Option (Grid 12) := box23830_9_gram75_leftRows.map Grid.ofRows
private theorem box23830_9_gram75_left_eq : splitChild? row23830Orientation.signs box23830_9_gram71_right 0 0 1 11 (147204588351812) false = box23830_9_gram75_left := by decide +kernel

private def box23830_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram71_right 0 0 1 11 (147204588351812) true).map Grid.toRows)
private def box23830_9_gram75_right : Option (Grid 12) := box23830_9_gram75_rightRows.map Grid.ofRows
private theorem box23830_9_gram75_right_eq : splitChild? row23830Orientation.signs box23830_9_gram71_right 0 0 1 11 (147204588351812) true = box23830_9_gram75_right := by decide +kernel

private def box23830_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram75_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_9_gram76_run0 : Option (Grid 12) := box23830_9_gram76_run0Rows.map Grid.ofRows
private theorem box23830_9_gram76_run0_eq : (box23830_9_gram75_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_9_gram76_run0 := by decide +kernel

private theorem box23830_9_gram76_run : box23830_9_gram75_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_9_gram76_run0 :=
  box23830_9_gram76_run0_eq

private def box23830_9_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram76_run0 0 0 0 5 (196735764336875) false).map Grid.toRows)
private def box23830_9_gram76_left : Option (Grid 12) := box23830_9_gram76_leftRows.map Grid.ofRows
private theorem box23830_9_gram76_left_eq : splitChild? row23830Orientation.signs box23830_9_gram76_run0 0 0 0 5 (196735764336875) false = box23830_9_gram76_left := by decide +kernel

private def box23830_9_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_9_gram76_run0 0 0 0 5 (196735764336875) true).map Grid.toRows)
private def box23830_9_gram76_right : Option (Grid 12) := box23830_9_gram76_rightRows.map Grid.ofRows
private theorem box23830_9_gram76_right_eq : splitChild? row23830Orientation.signs box23830_9_gram76_run0 0 0 0 5 (196735764336875) true = box23830_9_gram76_right := by decide +kernel

private def box23830_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram76_left.bind (run row23830Orientation.signs 32 0xa064a072a2b164b064a0b690ba4060a4a072a091a961a164a243a372a04164b0b6906190a27691b576a460b264b061b0b69095407420705360b2b690425032107385a394b25342537032b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_9_gram77_run0 : Option (Grid 12) := box23830_9_gram77_run0Rows.map Grid.ofRows
private theorem box23830_9_gram77_run0_eq : (box23830_9_gram76_left.bind (run row23830Orientation.signs 32 0xa064a072a2b164b064a0b690ba4060a4a072a091a961a164a243a372a04164b0b6906190a27691b576a460b264b061b0b69095407420705360b2b690425032107385a394b25342537032b3514351b0514051325021505310)) = box23830_9_gram77_run0 := by decide +kernel

private def box23830_9_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram77_run0.bind (run row23830Orientation.signs 12 0xa064a072a2b164b064a0b690ba4060a4a072a091a961a164))).map Grid.toRows)
private def box23830_9_gram77_run32 : Option (Grid 12) := box23830_9_gram77_run32Rows.map Grid.ofRows
private theorem box23830_9_gram77_run32_eq : (box23830_9_gram77_run0.bind (run row23830Orientation.signs 12 0xa064a072a2b164b064a0b690ba4060a4a072a091a961a164)) = box23830_9_gram77_run32 := by decide +kernel

private theorem box23830_9_gram77_run : box23830_9_gram76_left.bind (run row23830Orientation.signs 44 0xa064a072a2b164b064a0b690ba4060a4a072a091a961a164a243a372a04164b0b6906190a27691b576a460b264b061b0b69095407420705360b2b690425032107385a394b25342537032b3514351b0514051325021505310) = box23830_9_gram77_run32 :=
  run_from_eq row23830Orientation.signs 32 12 0xa064a072a2b164b064a0b690ba4060a4a072a091a961a164a243a372a04164b0b6906190a27691b576a460b264b061b0b69095407420705360b2b690425032107385a394b25342537032b3514351b0514051325021505310 box23830_9_gram77_run0_eq (box23830_9_gram77_run32_eq)

def box23830_9_gram77 : Tree 12 := .close 44 0xa064a072a2b164b064a0b690ba4060a4a072a091a961a164a243a372a04164b0b6906190a27691b576a460b264b061b0b69095407420705360b2b690425032107385a394b25342537032b3514351b0514051325021505310
private theorem box23830_9_gram77_checked : box23830_9_gram77.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram76_left = true :=
  Tree.checkToFrom_close_eq box23830_9_gram77_run (by decide +kernel)

private def box23830_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram76_right.bind (run row23830Orientation.signs 32 0x64b064a0b69060a4a064a072a09164b0b6907094a164a24360b2a372a961a04164b061b0b6906190321097b8a27676a4a1644253215360b2b73264b0b690649061903210a394a1947453215360b294b091b061b0b690321073859083b25321538053b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_9_gram78_run0 : Option (Grid 12) := box23830_9_gram78_run0Rows.map Grid.ofRows
private theorem box23830_9_gram78_run0_eq : (box23830_9_gram76_right.bind (run row23830Orientation.signs 32 0x64b064a0b69060a4a064a072a09164b0b6907094a164a24360b2a372a961a04164b061b0b6906190321097b8a27676a4a1644253215360b2b73264b0b690649061903210a394a1947453215360b294b091b061b0b690321073859083b25321538053b3514351b0514051325021505310)) = box23830_9_gram78_run0 := by decide +kernel

private def box23830_9_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram78_run0.bind (run row23830Orientation.signs 24 0x64b064a0b69060a4a064a072a09164b0b6907094a164a24360b2a372a961a04164b061b0b6906190321097b8a27676a4))).map Grid.toRows)
private def box23830_9_gram78_run32 : Option (Grid 12) := box23830_9_gram78_run32Rows.map Grid.ofRows
private theorem box23830_9_gram78_run32_eq : (box23830_9_gram78_run0.bind (run row23830Orientation.signs 24 0x64b064a0b69060a4a064a072a09164b0b6907094a164a24360b2a372a961a04164b061b0b6906190321097b8a27676a4)) = box23830_9_gram78_run32 := by decide +kernel

private theorem box23830_9_gram78_run : box23830_9_gram76_right.bind (run row23830Orientation.signs 56 0x64b064a0b69060a4a064a072a09164b0b6907094a164a24360b2a372a961a04164b061b0b6906190321097b8a27676a4a1644253215360b2b73264b0b690649061903210a394a1947453215360b294b091b061b0b690321073859083b25321538053b3514351b0514051325021505310) = box23830_9_gram78_run32 :=
  run_from_eq row23830Orientation.signs 32 24 0x64b064a0b69060a4a064a072a09164b0b6907094a164a24360b2a372a961a04164b061b0b6906190321097b8a27676a4a1644253215360b2b73264b0b690649061903210a394a1947453215360b294b091b061b0b690321073859083b25321538053b3514351b0514051325021505310 box23830_9_gram78_run0_eq (box23830_9_gram78_run32_eq)

def box23830_9_gram78 : Tree 12 := .close 56 0x64b064a0b69060a4a064a072a09164b0b6907094a164a24360b2a372a961a04164b061b0b6906190321097b8a27676a4a1644253215360b2b73264b0b690649061903210a394a1947453215360b294b091b061b0b690321073859083b25321538053b3514351b0514051325021505310
private theorem box23830_9_gram78_checked : box23830_9_gram78.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram76_right = true :=
  Tree.checkToFrom_close_eq box23830_9_gram78_run (by decide +kernel)

def box23830_9_gram76 : Tree 12 := .split 1 0x54b1 0 5 (196735764336875) box23830_9_gram77 box23830_9_gram78
private theorem box23830_9_gram76_checked : box23830_9_gram76.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram75_left = true :=
  Tree.checkToFrom_split_eq box23830_9_gram76_run box23830_9_gram76_left_eq box23830_9_gram76_right_eq box23830_9_gram77_checked box23830_9_gram78_checked

private def box23830_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram75_right.bind (run row23830Orientation.signs 3 0xb031b39898b1))).map Grid.toRows)
private def box23830_9_gram79_run0 : Option (Grid 12) := box23830_9_gram79_run0Rows.map Grid.ofRows
private theorem box23830_9_gram79_run0_eq : (box23830_9_gram75_right.bind (run row23830Orientation.signs 3 0xb031b39898b1)) = box23830_9_gram79_run0 := by decide +kernel

private theorem box23830_9_gram79_run : box23830_9_gram75_right.bind (run row23830Orientation.signs 3 0xb031b39898b1) = box23830_9_gram79_run0 :=
  box23830_9_gram79_run0_eq

def box23830_9_gram79 : Tree 12 := .close 3 0xb031b39898b1
private theorem box23830_9_gram79_checked : box23830_9_gram79.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram75_right = true :=
  Tree.checkToFrom_close_eq box23830_9_gram79_run (by decide +kernel)

def box23830_9_gram75 : Tree 12 := .split 0 0x0 1 11 (147204588351812) box23830_9_gram76 box23830_9_gram79
private theorem box23830_9_gram75_checked : box23830_9_gram75.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram71_right = true :=
  Tree.checkToFrom_split_eq box23830_9_gram75_run box23830_9_gram75_left_eq box23830_9_gram75_right_eq box23830_9_gram76_checked box23830_9_gram79_checked

def box23830_9_gram71 : Tree 12 := .split 3 0xa1b498b154b1 0 5 (185989286465910) box23830_9_gram72 box23830_9_gram75
private theorem box23830_9_gram71_checked : box23830_9_gram71.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram55_right = true :=
  Tree.checkToFrom_split_eq box23830_9_gram71_run box23830_9_gram71_left_eq box23830_9_gram71_right_eq box23830_9_gram72_checked box23830_9_gram75_checked

def box23830_9_gram55 : Tree 12 := .split 0 0x0 1 11 (135942117307276) box23830_9_gram56 box23830_9_gram71
private theorem box23830_9_gram55_checked : box23830_9_gram55.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram53_right = true :=
  Tree.checkToFrom_split_eq box23830_9_gram55_run box23830_9_gram55_left_eq box23830_9_gram55_right_eq box23830_9_gram56_checked box23830_9_gram71_checked

def box23830_9_gram53 : Tree 12 := .split 0 0x0 0 5 (164496330723980) box23830_9_gram54 box23830_9_gram55
private theorem box23830_9_gram53_checked : box23830_9_gram53.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box23830_9_gram53_run box23830_9_gram53_left_eq box23830_9_gram53_right_eq box23830_9_gram54_checked box23830_9_gram55_checked

private def box23830_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_9_gram52_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_9_gram80_run0 : Option (Grid 12) := box23830_9_gram80_run0Rows.map Grid.ofRows
private theorem box23830_9_gram80_run0_eq : (box23830_9_gram52_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_9_gram80_run0 := by decide +kernel

private theorem box23830_9_gram80_run : box23830_9_gram52_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_9_gram80_run0 :=
  box23830_9_gram80_run0_eq

def box23830_9_gram80 : Tree 12 := .close 1 0x98b1
private theorem box23830_9_gram80_checked : box23830_9_gram80.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box23830_9_gram80_run (by decide +kernel)

def box23830_9_gram52 : Tree 12 := .split 8 0x50212130321021532130321021533210 1 11 (158467059396349) box23830_9_gram53 box23830_9_gram80
theorem box23830_9_gram52_checked : box23830_9_gram52.checkToFrom row23830Orientation.signs (fun _ => false) box23830_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box23830_9_gram52_run box23830_9_gram52_left_eq box23830_9_gram52_right_eq box23830_9_gram53_checked box23830_9_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
