module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box11.Bounds

/-! # Gram checks for row 27704 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_11_gram56_run : box27704_11_gram0_right.bind (run row27704Orientation.signs 0 0x0) = box27704_11_gram0_right :=
  run_from_zero row27704Orientation.signs 0 box27704_11_gram0_right

private def box27704_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram0_right 0 0 2 3 (89969325270949) false).map Grid.toRows)
private def box27704_11_gram56_left : Option (Grid 12) := box27704_11_gram56_leftRows.map Grid.ofRows
private theorem box27704_11_gram56_left_eq : splitChild? row27704Orientation.signs box27704_11_gram0_right 0 0 2 3 (89969325270949) false = box27704_11_gram56_left := by decide +kernel

private def box27704_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram0_right 0 0 2 3 (89969325270949) true).map Grid.toRows)
private def box27704_11_gram56_right : Option (Grid 12) := box27704_11_gram56_rightRows.map Grid.ofRows
private theorem box27704_11_gram56_right_eq : splitChild? row27704Orientation.signs box27704_11_gram0_right 0 0 2 3 (89969325270949) true = box27704_11_gram56_right := by decide +kernel

private theorem box27704_11_gram57_run : box27704_11_gram56_left.bind (run row27704Orientation.signs 0 0x0) = box27704_11_gram56_left :=
  run_from_zero row27704Orientation.signs 0 box27704_11_gram56_left

private def box27704_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram56_left 0 0 0 8 (163571857746970) false).map Grid.toRows)
private def box27704_11_gram57_left : Option (Grid 12) := box27704_11_gram57_leftRows.map Grid.ofRows
private theorem box27704_11_gram57_left_eq : splitChild? row27704Orientation.signs box27704_11_gram56_left 0 0 0 8 (163571857746970) false = box27704_11_gram57_left := by decide +kernel

private def box27704_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram56_left 0 0 0 8 (163571857746970) true).map Grid.toRows)
private def box27704_11_gram57_right : Option (Grid 12) := box27704_11_gram57_rightRows.map Grid.ofRows
private theorem box27704_11_gram57_right_eq : splitChild? row27704Orientation.signs box27704_11_gram56_left 0 0 0 8 (163571857746970) true = box27704_11_gram57_right := by decide +kernel

private def box27704_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram57_left.bind (run row27704Orientation.signs 2 0xa0839083))).map Grid.toRows)
private def box27704_11_gram58_run0 : Option (Grid 12) := box27704_11_gram58_run0Rows.map Grid.ofRows
private theorem box27704_11_gram58_run0_eq : (box27704_11_gram57_left.bind (run row27704Orientation.signs 2 0xa0839083)) = box27704_11_gram58_run0 := by decide +kernel

private theorem box27704_11_gram58_run : box27704_11_gram57_left.bind (run row27704Orientation.signs 2 0xa0839083) = box27704_11_gram58_run0 :=
  box27704_11_gram58_run0_eq

private def box27704_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram58_run0 0 0 2 3 (57732647838023) false).map Grid.toRows)
private def box27704_11_gram58_left : Option (Grid 12) := box27704_11_gram58_leftRows.map Grid.ofRows
private theorem box27704_11_gram58_left_eq : splitChild? row27704Orientation.signs box27704_11_gram58_run0 0 0 2 3 (57732647838023) false = box27704_11_gram58_left := by decide +kernel

private def box27704_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram58_run0 0 0 2 3 (57732647838023) true).map Grid.toRows)
private def box27704_11_gram58_right : Option (Grid 12) := box27704_11_gram58_rightRows.map Grid.ofRows
private theorem box27704_11_gram58_right_eq : splitChild? row27704Orientation.signs box27704_11_gram58_run0 0 0 2 3 (57732647838023) true = box27704_11_gram58_right := by decide +kernel

private def box27704_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram58_left.bind (run row27704Orientation.signs 4 0xba81b132b2632130))).map Grid.toRows)
private def box27704_11_gram59_run0 : Option (Grid 12) := box27704_11_gram59_run0Rows.map Grid.ofRows
private theorem box27704_11_gram59_run0_eq : (box27704_11_gram58_left.bind (run row27704Orientation.signs 4 0xba81b132b2632130)) = box27704_11_gram59_run0 := by decide +kernel

private theorem box27704_11_gram59_run : box27704_11_gram58_left.bind (run row27704Orientation.signs 4 0xba81b132b2632130) = box27704_11_gram59_run0 :=
  box27704_11_gram59_run0_eq

private def box27704_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram59_run0 0 0 0 8 (141247229609602) false).map Grid.toRows)
private def box27704_11_gram59_left : Option (Grid 12) := box27704_11_gram59_leftRows.map Grid.ofRows
private theorem box27704_11_gram59_left_eq : splitChild? row27704Orientation.signs box27704_11_gram59_run0 0 0 0 8 (141247229609602) false = box27704_11_gram59_left := by decide +kernel

private def box27704_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram59_run0 0 0 0 8 (141247229609602) true).map Grid.toRows)
private def box27704_11_gram59_right : Option (Grid 12) := box27704_11_gram59_rightRows.map Grid.ofRows
private theorem box27704_11_gram59_right_eq : splitChild? row27704Orientation.signs box27704_11_gram59_run0 0 0 0 8 (141247229609602) true = box27704_11_gram59_right := by decide +kernel

private def box27704_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram59_left.bind (run row27704Orientation.signs 2 0x43808130))).map Grid.toRows)
private def box27704_11_gram60_run0 : Option (Grid 12) := box27704_11_gram60_run0Rows.map Grid.ofRows
private theorem box27704_11_gram60_run0_eq : (box27704_11_gram59_left.bind (run row27704Orientation.signs 2 0x43808130)) = box27704_11_gram60_run0 := by decide +kernel

private theorem box27704_11_gram60_run : box27704_11_gram59_left.bind (run row27704Orientation.signs 2 0x43808130) = box27704_11_gram60_run0 :=
  box27704_11_gram60_run0_eq

private def box27704_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram60_run0 0 0 2 3 (41614309121560) false).map Grid.toRows)
private def box27704_11_gram60_left : Option (Grid 12) := box27704_11_gram60_leftRows.map Grid.ofRows
private theorem box27704_11_gram60_left_eq : splitChild? row27704Orientation.signs box27704_11_gram60_run0 0 0 2 3 (41614309121560) false = box27704_11_gram60_left := by decide +kernel

private def box27704_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram60_run0 0 0 2 3 (41614309121560) true).map Grid.toRows)
private def box27704_11_gram60_right : Option (Grid 12) := box27704_11_gram60_rightRows.map Grid.ofRows
private theorem box27704_11_gram60_right_eq : splitChild? row27704Orientation.signs box27704_11_gram60_run0 0 0 2 3 (41614309121560) true = box27704_11_gram60_right := by decide +kernel

private def box27704_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram60_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130))).map Grid.toRows)
private def box27704_11_gram61_run0 : Option (Grid 12) := box27704_11_gram61_run0Rows.map Grid.ofRows
private theorem box27704_11_gram61_run0_eq : (box27704_11_gram60_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130)) = box27704_11_gram61_run0 := by decide +kernel

private theorem box27704_11_gram61_run : box27704_11_gram60_left.bind (run row27704Orientation.signs 5 0xa1b5ba81b132b2632130) = box27704_11_gram61_run0 :=
  box27704_11_gram61_run0_eq

private def box27704_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram61_run0 0 0 0 8 (130084915540918) false).map Grid.toRows)
private def box27704_11_gram61_left : Option (Grid 12) := box27704_11_gram61_leftRows.map Grid.ofRows
private theorem box27704_11_gram61_left_eq : splitChild? row27704Orientation.signs box27704_11_gram61_run0 0 0 0 8 (130084915540918) false = box27704_11_gram61_left := by decide +kernel

private def box27704_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram61_run0 0 0 0 8 (130084915540918) true).map Grid.toRows)
private def box27704_11_gram61_right : Option (Grid 12) := box27704_11_gram61_rightRows.map Grid.ofRows
private theorem box27704_11_gram61_right_eq : splitChild? row27704Orientation.signs box27704_11_gram61_run0 0 0 0 8 (130084915540918) true = box27704_11_gram61_right := by decide +kernel

private def box27704_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram61_left.bind (run row27704Orientation.signs 8 0x84907094408184909083a48140818130))).map Grid.toRows)
private def box27704_11_gram62_run0 : Option (Grid 12) := box27704_11_gram62_run0Rows.map Grid.ofRows
private theorem box27704_11_gram62_run0_eq : (box27704_11_gram61_left.bind (run row27704Orientation.signs 8 0x84907094408184909083a48140818130)) = box27704_11_gram62_run0 := by decide +kernel

private theorem box27704_11_gram62_run : box27704_11_gram61_left.bind (run row27704Orientation.signs 8 0x84907094408184909083a48140818130) = box27704_11_gram62_run0 :=
  box27704_11_gram62_run0_eq

private def box27704_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram62_run0 0 0 2 3 (33555139763329) false).map Grid.toRows)
private def box27704_11_gram62_left : Option (Grid 12) := box27704_11_gram62_leftRows.map Grid.ofRows
private theorem box27704_11_gram62_left_eq : splitChild? row27704Orientation.signs box27704_11_gram62_run0 0 0 2 3 (33555139763329) false = box27704_11_gram62_left := by decide +kernel

private def box27704_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram62_run0 0 0 2 3 (33555139763329) true).map Grid.toRows)
private def box27704_11_gram62_right : Option (Grid 12) := box27704_11_gram62_rightRows.map Grid.ofRows
private theorem box27704_11_gram62_right_eq : splitChild? row27704Orientation.signs box27704_11_gram62_run0 0 0 2 3 (33555139763329) true = box27704_11_gram62_right := by decide +kernel

private def box27704_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram62_left.bind (run row27704Orientation.signs 25 0x528782b5827552b3b26385b2b382b3528532753287a1874152b6a1b565b3b263b3827382b1827182b1328230523021307320))).map Grid.toRows)
private def box27704_11_gram63_run0 : Option (Grid 12) := box27704_11_gram63_run0Rows.map Grid.ofRows
private theorem box27704_11_gram63_run0_eq : (box27704_11_gram62_left.bind (run row27704Orientation.signs 25 0x528782b5827552b3b26385b2b382b3528532753287a1874152b6a1b565b3b263b3827382b1827182b1328230523021307320)) = box27704_11_gram63_run0 := by decide +kernel

private theorem box27704_11_gram63_run : box27704_11_gram62_left.bind (run row27704Orientation.signs 25 0x528782b5827552b3b26385b2b382b3528532753287a1874152b6a1b565b3b263b3827382b1827182b1328230523021307320) = box27704_11_gram63_run0 :=
  box27704_11_gram63_run0_eq

def box27704_11_gram63 : Tree 12 := .close 25 0x528782b5827552b3b26385b2b382b3528532753287a1874152b6a1b565b3b263b3827382b1827182b1328230523021307320
private theorem box27704_11_gram63_checked : box27704_11_gram63.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram62_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram63_run (by decide +kernel)

private def box27704_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram62_right.bind (run row27704Orientation.signs 6 0x42a7a274a281428182302130))).map Grid.toRows)
private def box27704_11_gram64_run0 : Option (Grid 12) := box27704_11_gram64_run0Rows.map Grid.ofRows
private theorem box27704_11_gram64_run0_eq : (box27704_11_gram62_right.bind (run row27704Orientation.signs 6 0x42a7a274a281428182302130)) = box27704_11_gram64_run0 := by decide +kernel

private theorem box27704_11_gram64_run : box27704_11_gram62_right.bind (run row27704Orientation.signs 6 0x42a7a274a281428182302130) = box27704_11_gram64_run0 :=
  box27704_11_gram64_run0_eq

def box27704_11_gram64 : Tree 12 := .close 6 0x42a7a274a281428182302130
private theorem box27704_11_gram64_checked : box27704_11_gram64.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram64_run (by decide +kernel)

def box27704_11_gram62 : Tree 12 := .split 8 0x84907094408184909083a48140818130 2 3 (33555139763329) box27704_11_gram63 box27704_11_gram64
private theorem box27704_11_gram62_checked : box27704_11_gram62.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram61_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram62_run box27704_11_gram62_left_eq box27704_11_gram62_right_eq box27704_11_gram63_checked box27704_11_gram64_checked

private def box27704_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram61_right.bind (run row27704Orientation.signs 5 0x84909083a48140818130))).map Grid.toRows)
private def box27704_11_gram65_run0 : Option (Grid 12) := box27704_11_gram65_run0Rows.map Grid.ofRows
private theorem box27704_11_gram65_run0_eq : (box27704_11_gram61_right.bind (run row27704Orientation.signs 5 0x84909083a48140818130)) = box27704_11_gram65_run0 := by decide +kernel

private theorem box27704_11_gram65_run : box27704_11_gram61_right.bind (run row27704Orientation.signs 5 0x84909083a48140818130) = box27704_11_gram65_run0 :=
  box27704_11_gram65_run0_eq

private def box27704_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram65_run0 0 0 2 3 (33555139763329) false).map Grid.toRows)
private def box27704_11_gram65_left : Option (Grid 12) := box27704_11_gram65_leftRows.map Grid.ofRows
private theorem box27704_11_gram65_left_eq : splitChild? row27704Orientation.signs box27704_11_gram65_run0 0 0 2 3 (33555139763329) false = box27704_11_gram65_left := by decide +kernel

private def box27704_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram65_run0 0 0 2 3 (33555139763329) true).map Grid.toRows)
private def box27704_11_gram65_right : Option (Grid 12) := box27704_11_gram65_rightRows.map Grid.ofRows
private theorem box27704_11_gram65_right_eq : splitChild? row27704Orientation.signs box27704_11_gram65_run0 0 0 2 3 (33555139763329) true = box27704_11_gram65_right := by decide +kernel

private def box27704_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram65_left.bind (run row27704Orientation.signs 24 0x842042a7a287a2b582b5ba8552b3b26385b2b382b3528532a481874152b6a1b565b3b263b382b1827182823052302130))).map Grid.toRows)
private def box27704_11_gram66_run0 : Option (Grid 12) := box27704_11_gram66_run0Rows.map Grid.ofRows
private theorem box27704_11_gram66_run0_eq : (box27704_11_gram65_left.bind (run row27704Orientation.signs 24 0x842042a7a287a2b582b5ba8552b3b26385b2b382b3528532a481874152b6a1b565b3b263b382b1827182823052302130)) = box27704_11_gram66_run0 := by decide +kernel

private theorem box27704_11_gram66_run : box27704_11_gram65_left.bind (run row27704Orientation.signs 24 0x842042a7a287a2b582b5ba8552b3b26385b2b382b3528532a481874152b6a1b565b3b263b382b1827182823052302130) = box27704_11_gram66_run0 :=
  box27704_11_gram66_run0_eq

def box27704_11_gram66 : Tree 12 := .close 24 0x842042a7a287a2b582b5ba8552b3b26385b2b382b3528532a481874152b6a1b565b3b263b382b1827182823052302130
private theorem box27704_11_gram66_checked : box27704_11_gram66.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram65_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram66_run (by decide +kernel)

private def box27704_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram65_right.bind (run row27704Orientation.signs 7 0x42a7a274a472a281428182302130))).map Grid.toRows)
private def box27704_11_gram67_run0 : Option (Grid 12) := box27704_11_gram67_run0Rows.map Grid.ofRows
private theorem box27704_11_gram67_run0_eq : (box27704_11_gram65_right.bind (run row27704Orientation.signs 7 0x42a7a274a472a281428182302130)) = box27704_11_gram67_run0 := by decide +kernel

private theorem box27704_11_gram67_run : box27704_11_gram65_right.bind (run row27704Orientation.signs 7 0x42a7a274a472a281428182302130) = box27704_11_gram67_run0 :=
  box27704_11_gram67_run0_eq

def box27704_11_gram67 : Tree 12 := .close 7 0x42a7a274a472a281428182302130
private theorem box27704_11_gram67_checked : box27704_11_gram67.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram67_run (by decide +kernel)

def box27704_11_gram65 : Tree 12 := .split 5 0x84909083a48140818130 2 3 (33555139763329) box27704_11_gram66 box27704_11_gram67
private theorem box27704_11_gram65_checked : box27704_11_gram65.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram61_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram65_run box27704_11_gram65_left_eq box27704_11_gram65_right_eq box27704_11_gram66_checked box27704_11_gram67_checked

def box27704_11_gram61 : Tree 12 := .split 5 0xa1b5ba81b132b2632130 0 8 (130084915540918) box27704_11_gram62 box27704_11_gram65
private theorem box27704_11_gram61_checked : box27704_11_gram61.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram61_run box27704_11_gram61_left_eq box27704_11_gram61_right_eq box27704_11_gram62_checked box27704_11_gram65_checked

private def box27704_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram60_right.bind (run row27704Orientation.signs 14 0xa274a472a481a28142a7a1b5ba81a481a281a1b5b132423182302130))).map Grid.toRows)
private def box27704_11_gram68_run0 : Option (Grid 12) := box27704_11_gram68_run0Rows.map Grid.ofRows
private theorem box27704_11_gram68_run0_eq : (box27704_11_gram60_right.bind (run row27704Orientation.signs 14 0xa274a472a481a28142a7a1b5ba81a481a281a1b5b132423182302130)) = box27704_11_gram68_run0 := by decide +kernel

private theorem box27704_11_gram68_run : box27704_11_gram60_right.bind (run row27704Orientation.signs 14 0xa274a472a481a28142a7a1b5ba81a481a281a1b5b132423182302130) = box27704_11_gram68_run0 :=
  box27704_11_gram68_run0_eq

def box27704_11_gram68 : Tree 12 := .close 14 0xa274a472a481a28142a7a1b5ba81a481a281a1b5b132423182302130
private theorem box27704_11_gram68_checked : box27704_11_gram68.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram68_run (by decide +kernel)

def box27704_11_gram60 : Tree 12 := .split 2 0x43808130 2 3 (41614309121560) box27704_11_gram61 box27704_11_gram68
private theorem box27704_11_gram60_checked : box27704_11_gram60.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram59_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram60_run box27704_11_gram60_left_eq box27704_11_gram60_right_eq box27704_11_gram61_checked box27704_11_gram68_checked

private def box27704_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram59_right.bind (run row27704Orientation.signs 32 0xa1b5819390834391a0918091ba8140818490914091308130a1b581939083809140818490914091308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490914081934091914040919140913090834081849091808130))).map Grid.toRows)
private def box27704_11_gram69_run0 : Option (Grid 12) := box27704_11_gram69_run0Rows.map Grid.ofRows
private theorem box27704_11_gram69_run0_eq : (box27704_11_gram59_right.bind (run row27704Orientation.signs 32 0xa1b5819390834391a0918091ba8140818490914091308130a1b581939083809140818490914091308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490914081934091914040919140913090834081849091808130)) = box27704_11_gram69_run0 := by decide +kernel

private def box27704_11_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram69_run0.bind (run row27704Orientation.signs 32 0xa1b5819390834391a0918091ba8140818490914091308130a1b5819390838091408184909140913081939083809140818490914091308130819390838091408184909140913081308193908380914081849091409130819390838091408184909140))).map Grid.toRows)
private def box27704_11_gram69_run32 : Option (Grid 12) := box27704_11_gram69_run32Rows.map Grid.ofRows
private theorem box27704_11_gram69_run32_eq : (box27704_11_gram69_run0.bind (run row27704Orientation.signs 32 0xa1b5819390834391a0918091ba8140818490914091308130a1b5819390838091408184909140913081939083809140818490914091308130819390838091408184909140913081308193908380914081849091409130819390838091408184909140)) = box27704_11_gram69_run32 := by decide +kernel

private def box27704_11_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram69_run32.bind (run row27704Orientation.signs 17 0xa1b5819390834391a0918091ba8140818490914091308130a1b58193908380914081))).map Grid.toRows)
private def box27704_11_gram69_run64 : Option (Grid 12) := box27704_11_gram69_run64Rows.map Grid.ofRows
private theorem box27704_11_gram69_run64_eq : (box27704_11_gram69_run32.bind (run row27704Orientation.signs 17 0xa1b5819390834391a0918091ba8140818490914091308130a1b58193908380914081)) = box27704_11_gram69_run64 := by decide +kernel

private theorem box27704_11_gram69_run : box27704_11_gram59_right.bind (run row27704Orientation.signs 81 0xa1b5819390834391a0918091ba8140818490914091308130a1b581939083809140818490914091308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490914081934091914040919140913090834081849091808130) = box27704_11_gram69_run64 :=
  run_from_eq row27704Orientation.signs 32 49 0xa1b5819390834391a0918091ba8140818490914091308130a1b581939083809140818490914091308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490914081934091914040919140913090834081849091808130 box27704_11_gram69_run0_eq (run_from_eq row27704Orientation.signs 32 17 0xa1b5819390834391a0918091ba8140818490914091308130a1b5819390838091408184909140913081939083809140818490914091308130819390838091408184909140913081308193908380914081849091409130819390838091408184909140 box27704_11_gram69_run32_eq (box27704_11_gram69_run64_eq))

private def box27704_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram69_run64 0 0 2 3 (41614309121560) false).map Grid.toRows)
private def box27704_11_gram69_left : Option (Grid 12) := box27704_11_gram69_leftRows.map Grid.ofRows
private theorem box27704_11_gram69_left_eq : splitChild? row27704Orientation.signs box27704_11_gram69_run64 0 0 2 3 (41614309121560) false = box27704_11_gram69_left := by decide +kernel

private def box27704_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram69_run64 0 0 2 3 (41614309121560) true).map Grid.toRows)
private def box27704_11_gram69_right : Option (Grid 12) := box27704_11_gram69_rightRows.map Grid.ofRows
private theorem box27704_11_gram69_right_eq : splitChild? row27704Orientation.signs box27704_11_gram69_run64 0 0 2 3 (41614309121560) true = box27704_11_gram69_right := by decide +kernel

private def box27704_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram69_left.bind (run row27704Orientation.signs 32 0x8490842042a78094908340838043a2814081849043908190a48021808240914042a7a1b58094a2b3819342839083ba32a091a281a0814081804184908190a480a380914082309130a1b5a274819342839083ba32a091a08140818041a4908490a480a380914082309130813042a7a1b5a2b381939083a091ba81a081408180418490a480a380914091308130a1b581939083b132a091ba81408180418490914091308130a1b581939083b263b132ba814081804184909140913081302130))).map Grid.toRows)
private def box27704_11_gram70_run0 : Option (Grid 12) := box27704_11_gram70_run0Rows.map Grid.ofRows
private theorem box27704_11_gram70_run0_eq : (box27704_11_gram69_left.bind (run row27704Orientation.signs 32 0x8490842042a78094908340838043a2814081849043908190a48021808240914042a7a1b58094a2b3819342839083ba32a091a281a0814081804184908190a480a380914082309130a1b5a274819342839083ba32a091a08140818041a4908490a480a380914082309130813042a7a1b5a2b381939083a091ba81a081408180418490a480a380914091308130a1b581939083b132a091ba81408180418490914091308130a1b581939083b263b132ba814081804184909140913081302130)) = box27704_11_gram70_run0 := by decide +kernel

private def box27704_11_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram70_run0.bind (run row27704Orientation.signs 32 0x8490842042a78094908340838043a2814081849043908190a48021808240914042a7a1b58094a2b3819342839083ba32a091a281a0814081804184908190a480a380914082309130a1b5a274819342839083ba32a091a08140818041a4908490a480a380914082309130813042a7a1b5a2b381939083a091ba81a0814081))).map Grid.toRows)
private def box27704_11_gram70_run32 : Option (Grid 12) := box27704_11_gram70_run32Rows.map Grid.ofRows
private theorem box27704_11_gram70_run32_eq : (box27704_11_gram70_run0.bind (run row27704Orientation.signs 32 0x8490842042a78094908340838043a2814081849043908190a48021808240914042a7a1b58094a2b3819342839083ba32a091a281a0814081804184908190a480a380914082309130a1b5a274819342839083ba32a091a08140818041a4908490a480a380914082309130813042a7a1b5a2b381939083a091ba81a0814081)) = box27704_11_gram70_run32 := by decide +kernel

private def box27704_11_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram70_run32.bind (run row27704Orientation.signs 31 0x8490842042a78094908340838043a2814081849043908190a48021808240914042a7a1b58094a2b3819342839083ba32a091a281a0814081804184908190))).map Grid.toRows)
private def box27704_11_gram70_run64 : Option (Grid 12) := box27704_11_gram70_run64Rows.map Grid.ofRows
private theorem box27704_11_gram70_run64_eq : (box27704_11_gram70_run32.bind (run row27704Orientation.signs 31 0x8490842042a78094908340838043a2814081849043908190a48021808240914042a7a1b58094a2b3819342839083ba32a091a281a0814081804184908190)) = box27704_11_gram70_run64 := by decide +kernel

private theorem box27704_11_gram70_run : box27704_11_gram69_left.bind (run row27704Orientation.signs 95 0x8490842042a78094908340838043a2814081849043908190a48021808240914042a7a1b58094a2b3819342839083ba32a091a281a0814081804184908190a480a380914082309130a1b5a274819342839083ba32a091a08140818041a4908490a480a380914082309130813042a7a1b5a2b381939083a091ba81a081408180418490a480a380914091308130a1b581939083b132a091ba81408180418490914091308130a1b581939083b263b132ba814081804184909140913081302130) = box27704_11_gram70_run64 :=
  run_from_eq row27704Orientation.signs 32 63 0x8490842042a78094908340838043a2814081849043908190a48021808240914042a7a1b58094a2b3819342839083ba32a091a281a0814081804184908190a480a380914082309130a1b5a274819342839083ba32a091a08140818041a4908490a480a380914082309130813042a7a1b5a2b381939083a091ba81a081408180418490a480a380914091308130a1b581939083b132a091ba81408180418490914091308130a1b581939083b263b132ba814081804184909140913081302130 box27704_11_gram70_run0_eq (run_from_eq row27704Orientation.signs 32 31 0x8490842042a78094908340838043a2814081849043908190a48021808240914042a7a1b58094a2b3819342839083ba32a091a281a0814081804184908190a480a380914082309130a1b5a274819342839083ba32a091a08140818041a4908490a480a380914082309130813042a7a1b5a2b381939083a091ba81a0814081 box27704_11_gram70_run32_eq (box27704_11_gram70_run64_eq))

def box27704_11_gram70 : Tree 12 := .close 95 0x8490842042a78094908340838043a2814081849043908190a48021808240914042a7a1b58094a2b3819342839083ba32a091a281a0814081804184908190a480a380914082309130a1b5a274819342839083ba32a091a08140818041a4908490a480a380914082309130813042a7a1b5a2b381939083a091ba81a081408180418490a480a380914091308130a1b581939083b132a091ba81408180418490914091308130a1b581939083b263b132ba814081804184909140913081302130
private theorem box27704_11_gram70_checked : box27704_11_gram70.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram69_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram70_run (by decide +kernel)

private def box27704_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram69_right.bind (run row27704Orientation.signs 13 0x82a1824042a7a1b5a274a472b132a28142814231a48082302130))).map Grid.toRows)
private def box27704_11_gram71_run0 : Option (Grid 12) := box27704_11_gram71_run0Rows.map Grid.ofRows
private theorem box27704_11_gram71_run0_eq : (box27704_11_gram69_right.bind (run row27704Orientation.signs 13 0x82a1824042a7a1b5a274a472b132a28142814231a48082302130)) = box27704_11_gram71_run0 := by decide +kernel

private theorem box27704_11_gram71_run : box27704_11_gram69_right.bind (run row27704Orientation.signs 13 0x82a1824042a7a1b5a274a472b132a28142814231a48082302130) = box27704_11_gram71_run0 :=
  box27704_11_gram71_run0_eq

def box27704_11_gram71 : Tree 12 := .close 13 0x82a1824042a7a1b5a274a472b132a28142814231a48082302130
private theorem box27704_11_gram71_checked : box27704_11_gram71.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram69_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram71_run (by decide +kernel)

def box27704_11_gram69 : Tree 12 := .split 81 0xa1b5819390834391a0918091ba8140818490914091308130a1b581939083809140818490914091308193908380914081849091409130813081939083809140818490914091308130819390838091408184909140913081939083809140818490914091308193908380914081849091409130819390838091408184909140913081939083809140818490914081934091914040919140913090834081849091808130 2 3 (41614309121560) box27704_11_gram70 box27704_11_gram71
private theorem box27704_11_gram69_checked : box27704_11_gram69.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram59_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram69_run box27704_11_gram69_left_eq box27704_11_gram69_right_eq box27704_11_gram70_checked box27704_11_gram71_checked

def box27704_11_gram59 : Tree 12 := .split 4 0xba81b132b2632130 0 8 (141247229609602) box27704_11_gram60 box27704_11_gram69
private theorem box27704_11_gram59_checked : box27704_11_gram59.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram59_run box27704_11_gram59_left_eq box27704_11_gram59_right_eq box27704_11_gram60_checked box27704_11_gram69_checked

private def box27704_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram58_right.bind (run row27704Orientation.signs 5 0x82b3b263b28182302130))).map Grid.toRows)
private def box27704_11_gram72_run0 : Option (Grid 12) := box27704_11_gram72_run0Rows.map Grid.ofRows
private theorem box27704_11_gram72_run0_eq : (box27704_11_gram58_right.bind (run row27704Orientation.signs 5 0x82b3b263b28182302130)) = box27704_11_gram72_run0 := by decide +kernel

private theorem box27704_11_gram72_run : box27704_11_gram58_right.bind (run row27704Orientation.signs 5 0x82b3b263b28182302130) = box27704_11_gram72_run0 :=
  box27704_11_gram72_run0_eq

private def box27704_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram72_run0 0 0 0 8 (141247229609602) false).map Grid.toRows)
private def box27704_11_gram72_left : Option (Grid 12) := box27704_11_gram72_leftRows.map Grid.ofRows
private theorem box27704_11_gram72_left_eq : splitChild? row27704Orientation.signs box27704_11_gram72_run0 0 0 0 8 (141247229609602) false = box27704_11_gram72_left := by decide +kernel

private def box27704_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram72_run0 0 0 0 8 (141247229609602) true).map Grid.toRows)
private def box27704_11_gram72_right : Option (Grid 12) := box27704_11_gram72_rightRows.map Grid.ofRows
private theorem box27704_11_gram72_right_eq : splitChild? row27704Orientation.signs box27704_11_gram72_run0 0 0 0 8 (141247229609602) true = box27704_11_gram72_right := by decide +kernel

private def box27704_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram72_left.bind (run row27704Orientation.signs 6 0x408184909083408143808130))).map Grid.toRows)
private def box27704_11_gram73_run0 : Option (Grid 12) := box27704_11_gram73_run0Rows.map Grid.ofRows
private theorem box27704_11_gram73_run0_eq : (box27704_11_gram72_left.bind (run row27704Orientation.signs 6 0x408184909083408143808130)) = box27704_11_gram73_run0 := by decide +kernel

private theorem box27704_11_gram73_run : box27704_11_gram72_left.bind (run row27704Orientation.signs 6 0x408184909083408143808130) = box27704_11_gram73_run0 :=
  box27704_11_gram73_run0_eq

private def box27704_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram73_run0 0 0 2 3 (73850986554486) false).map Grid.toRows)
private def box27704_11_gram73_left : Option (Grid 12) := box27704_11_gram73_leftRows.map Grid.ofRows
private theorem box27704_11_gram73_left_eq : splitChild? row27704Orientation.signs box27704_11_gram73_run0 0 0 2 3 (73850986554486) false = box27704_11_gram73_left := by decide +kernel

private def box27704_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram73_run0 0 0 2 3 (73850986554486) true).map Grid.toRows)
private def box27704_11_gram73_right : Option (Grid 12) := box27704_11_gram73_rightRows.map Grid.ofRows
private theorem box27704_11_gram73_right_eq : splitChild? row27704Orientation.signs box27704_11_gram73_run0 0 0 2 3 (73850986554486) true = box27704_11_gram73_right := by decide +kernel

private def box27704_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram73_left.bind (run row27704Orientation.signs 20 0xa482a472a281824042a7a1b5a274a472ba81a481a281a1b5b132ba81b263b1324281423182302130))).map Grid.toRows)
private def box27704_11_gram74_run0 : Option (Grid 12) := box27704_11_gram74_run0Rows.map Grid.ofRows
private theorem box27704_11_gram74_run0_eq : (box27704_11_gram73_left.bind (run row27704Orientation.signs 20 0xa482a472a281824042a7a1b5a274a472ba81a481a281a1b5b132ba81b263b1324281423182302130)) = box27704_11_gram74_run0 := by decide +kernel

private theorem box27704_11_gram74_run : box27704_11_gram73_left.bind (run row27704Orientation.signs 20 0xa482a472a281824042a7a1b5a274a472ba81a481a281a1b5b132ba81b263b1324281423182302130) = box27704_11_gram74_run0 :=
  box27704_11_gram74_run0_eq

def box27704_11_gram74 : Tree 12 := .close 20 0xa482a472a281824042a7a1b5a274a472ba81a481a281a1b5b132ba81b263b1324281423182302130
private theorem box27704_11_gram74_checked : box27704_11_gram74.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram73_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram74_run (by decide +kernel)

private def box27704_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram73_right.bind (run row27704Orientation.signs 26 0x82a1a281824142a7a1b5a274a472ba81a281a49042a7a1b5a082b132ba81a490a29082b3b2839283a082b1324231a28082302130))).map Grid.toRows)
private def box27704_11_gram75_run0 : Option (Grid 12) := box27704_11_gram75_run0Rows.map Grid.ofRows
private theorem box27704_11_gram75_run0_eq : (box27704_11_gram73_right.bind (run row27704Orientation.signs 26 0x82a1a281824142a7a1b5a274a472ba81a281a49042a7a1b5a082b132ba81a490a29082b3b2839283a082b1324231a28082302130)) = box27704_11_gram75_run0 := by decide +kernel

private theorem box27704_11_gram75_run : box27704_11_gram73_right.bind (run row27704Orientation.signs 26 0x82a1a281824142a7a1b5a274a472ba81a281a49042a7a1b5a082b132ba81a490a29082b3b2839283a082b1324231a28082302130) = box27704_11_gram75_run0 :=
  box27704_11_gram75_run0_eq

def box27704_11_gram75 : Tree 12 := .close 26 0x82a1a281824142a7a1b5a274a472ba81a281a49042a7a1b5a082b132ba81a490a29082b3b2839283a082b1324231a28082302130
private theorem box27704_11_gram75_checked : box27704_11_gram75.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram73_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram75_run (by decide +kernel)

def box27704_11_gram73 : Tree 12 := .split 6 0x408184909083408143808130 2 3 (73850986554486) box27704_11_gram74 box27704_11_gram75
private theorem box27704_11_gram73_checked : box27704_11_gram73.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram72_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram73_run box27704_11_gram73_left_eq box27704_11_gram73_right_eq box27704_11_gram74_checked box27704_11_gram75_checked

private def box27704_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram72_right.bind (run row27704Orientation.signs 28 0xa274a472a481a28142a7a1b58193ba814231a4809140b1988193a0824091a28091409130a0839083b982a082439140818490918082308130))).map Grid.toRows)
private def box27704_11_gram76_run0 : Option (Grid 12) := box27704_11_gram76_run0Rows.map Grid.ofRows
private theorem box27704_11_gram76_run0_eq : (box27704_11_gram72_right.bind (run row27704Orientation.signs 28 0xa274a472a481a28142a7a1b58193ba814231a4809140b1988193a0824091a28091409130a0839083b982a082439140818490918082308130)) = box27704_11_gram76_run0 := by decide +kernel

private theorem box27704_11_gram76_run : box27704_11_gram72_right.bind (run row27704Orientation.signs 28 0xa274a472a481a28142a7a1b58193ba814231a4809140b1988193a0824091a28091409130a0839083b982a082439140818490918082308130) = box27704_11_gram76_run0 :=
  box27704_11_gram76_run0_eq

def box27704_11_gram76 : Tree 12 := .close 28 0xa274a472a481a28142a7a1b58193ba814231a4809140b1988193a0824091a28091409130a0839083b982a082439140818490918082308130
private theorem box27704_11_gram76_checked : box27704_11_gram76.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram72_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram76_run (by decide +kernel)

def box27704_11_gram72 : Tree 12 := .split 5 0x82b3b263b28182302130 0 8 (141247229609602) box27704_11_gram73 box27704_11_gram76
private theorem box27704_11_gram72_checked : box27704_11_gram72.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram58_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram72_run box27704_11_gram72_left_eq box27704_11_gram72_right_eq box27704_11_gram73_checked box27704_11_gram76_checked

def box27704_11_gram58 : Tree 12 := .split 2 0xa0839083 2 3 (57732647838023) box27704_11_gram59 box27704_11_gram72
private theorem box27704_11_gram58_checked : box27704_11_gram58.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram58_run box27704_11_gram58_left_eq box27704_11_gram58_right_eq box27704_11_gram59_checked box27704_11_gram72_checked

private def box27704_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram57_right.bind (run row27704Orientation.signs 2 0x91409083))).map Grid.toRows)
private def box27704_11_gram77_run0 : Option (Grid 12) := box27704_11_gram77_run0Rows.map Grid.ofRows
private theorem box27704_11_gram77_run0_eq : (box27704_11_gram57_right.bind (run row27704Orientation.signs 2 0x91409083)) = box27704_11_gram77_run0 := by decide +kernel

private theorem box27704_11_gram77_run : box27704_11_gram57_right.bind (run row27704Orientation.signs 2 0x91409083) = box27704_11_gram77_run0 :=
  box27704_11_gram77_run0_eq

private def box27704_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram77_run0 0 0 2 3 (57732647838023) false).map Grid.toRows)
private def box27704_11_gram77_left : Option (Grid 12) := box27704_11_gram77_leftRows.map Grid.ofRows
private theorem box27704_11_gram77_left_eq : splitChild? row27704Orientation.signs box27704_11_gram77_run0 0 0 2 3 (57732647838023) false = box27704_11_gram77_left := by decide +kernel

private def box27704_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram77_run0 0 0 2 3 (57732647838023) true).map Grid.toRows)
private def box27704_11_gram77_right : Option (Grid 12) := box27704_11_gram77_rightRows.map Grid.ofRows
private theorem box27704_11_gram77_right_eq : splitChild? row27704Orientation.signs box27704_11_gram77_run0 0 0 2 3 (57732647838023) true = box27704_11_gram77_right := by decide +kernel

private theorem box27704_11_gram78_run : box27704_11_gram77_left.bind (run row27704Orientation.signs 0 0x0) = box27704_11_gram77_left :=
  run_from_zero row27704Orientation.signs 0 box27704_11_gram77_left

private def box27704_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram77_left 0 0 0 8 (185896485884338) false).map Grid.toRows)
private def box27704_11_gram78_left : Option (Grid 12) := box27704_11_gram78_leftRows.map Grid.ofRows
private theorem box27704_11_gram78_left_eq : splitChild? row27704Orientation.signs box27704_11_gram77_left 0 0 0 8 (185896485884338) false = box27704_11_gram78_left := by decide +kernel

private def box27704_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_11_gram77_left 0 0 0 8 (185896485884338) true).map Grid.toRows)
private def box27704_11_gram78_right : Option (Grid 12) := box27704_11_gram78_rightRows.map Grid.ofRows
private theorem box27704_11_gram78_right_eq : splitChild? row27704Orientation.signs box27704_11_gram77_left 0 0 0 8 (185896485884338) true = box27704_11_gram78_right := by decide +kernel

private def box27704_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram78_left.bind (run row27704Orientation.signs 3 0x109391808130))).map Grid.toRows)
private def box27704_11_gram79_run0 : Option (Grid 12) := box27704_11_gram79_run0Rows.map Grid.ofRows
private theorem box27704_11_gram79_run0_eq : (box27704_11_gram78_left.bind (run row27704Orientation.signs 3 0x109391808130)) = box27704_11_gram79_run0 := by decide +kernel

private theorem box27704_11_gram79_run : box27704_11_gram78_left.bind (run row27704Orientation.signs 3 0x109391808130) = box27704_11_gram79_run0 :=
  box27704_11_gram79_run0_eq

def box27704_11_gram79 : Tree 12 := .close 3 0x109391808130
private theorem box27704_11_gram79_checked : box27704_11_gram79.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram78_left = true :=
  Tree.checkToFrom_close_eq box27704_11_gram79_run (by decide +kernel)

private def box27704_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram78_right.bind (run row27704Orientation.signs 3 0x983191808130))).map Grid.toRows)
private def box27704_11_gram80_run0 : Option (Grid 12) := box27704_11_gram80_run0Rows.map Grid.ofRows
private theorem box27704_11_gram80_run0_eq : (box27704_11_gram78_right.bind (run row27704Orientation.signs 3 0x983191808130)) = box27704_11_gram80_run0 := by decide +kernel

private theorem box27704_11_gram80_run : box27704_11_gram78_right.bind (run row27704Orientation.signs 3 0x983191808130) = box27704_11_gram80_run0 :=
  box27704_11_gram80_run0_eq

def box27704_11_gram80 : Tree 12 := .close 3 0x983191808130
private theorem box27704_11_gram80_checked : box27704_11_gram80.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram78_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram80_run (by decide +kernel)

def box27704_11_gram78 : Tree 12 := .split 0 0x0 0 8 (185896485884338) box27704_11_gram79 box27704_11_gram80
private theorem box27704_11_gram78_checked : box27704_11_gram78.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram77_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram78_run box27704_11_gram78_left_eq box27704_11_gram78_right_eq box27704_11_gram79_checked box27704_11_gram80_checked

private def box27704_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram77_right.bind (run row27704Orientation.signs 4 0x823032b882b38230))).map Grid.toRows)
private def box27704_11_gram81_run0 : Option (Grid 12) := box27704_11_gram81_run0Rows.map Grid.ofRows
private theorem box27704_11_gram81_run0_eq : (box27704_11_gram77_right.bind (run row27704Orientation.signs 4 0x823032b882b38230)) = box27704_11_gram81_run0 := by decide +kernel

private theorem box27704_11_gram81_run : box27704_11_gram77_right.bind (run row27704Orientation.signs 4 0x823032b882b38230) = box27704_11_gram81_run0 :=
  box27704_11_gram81_run0_eq

def box27704_11_gram81 : Tree 12 := .close 4 0x823032b882b38230
private theorem box27704_11_gram81_checked : box27704_11_gram81.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram77_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram81_run (by decide +kernel)

def box27704_11_gram77 : Tree 12 := .split 2 0x91409083 2 3 (57732647838023) box27704_11_gram78 box27704_11_gram81
private theorem box27704_11_gram77_checked : box27704_11_gram77.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram77_run box27704_11_gram77_left_eq box27704_11_gram77_right_eq box27704_11_gram78_checked box27704_11_gram81_checked

def box27704_11_gram57 : Tree 12 := .split 0 0x0 0 8 (163571857746970) box27704_11_gram58 box27704_11_gram77
private theorem box27704_11_gram57_checked : box27704_11_gram57.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box27704_11_gram57_run box27704_11_gram57_left_eq box27704_11_gram57_right_eq box27704_11_gram58_checked box27704_11_gram77_checked

private def box27704_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram56_right.bind (run row27704Orientation.signs 32 0xa274a472a28142314321a4902130321042a7a1b582b39083a092b382a182b13281328032ba81a490a290438082302130321082b3b2839283a0839083a182a082b132813280322130321082b3b28321303210b398a298b98282302130))).map Grid.toRows)
private def box27704_11_gram82_run0 : Option (Grid 12) := box27704_11_gram82_run0Rows.map Grid.ofRows
private theorem box27704_11_gram82_run0_eq : (box27704_11_gram56_right.bind (run row27704Orientation.signs 32 0xa274a472a28142314321a4902130321042a7a1b582b39083a092b382a182b13281328032ba81a490a290438082302130321082b3b2839283a0839083a182a082b132813280322130321082b3b28321303210b398a298b98282302130)) = box27704_11_gram82_run0 := by decide +kernel

private def box27704_11_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_11_gram82_run0.bind (run row27704Orientation.signs 14 0xa274a472a28142314321a4902130321042a7a1b582b39083a092b382))).map Grid.toRows)
private def box27704_11_gram82_run32 : Option (Grid 12) := box27704_11_gram82_run32Rows.map Grid.ofRows
private theorem box27704_11_gram82_run32_eq : (box27704_11_gram82_run0.bind (run row27704Orientation.signs 14 0xa274a472a28142314321a4902130321042a7a1b582b39083a092b382)) = box27704_11_gram82_run32 := by decide +kernel

private theorem box27704_11_gram82_run : box27704_11_gram56_right.bind (run row27704Orientation.signs 46 0xa274a472a28142314321a4902130321042a7a1b582b39083a092b382a182b13281328032ba81a490a290438082302130321082b3b2839283a0839083a182a082b132813280322130321082b3b28321303210b398a298b98282302130) = box27704_11_gram82_run32 :=
  run_from_eq row27704Orientation.signs 32 14 0xa274a472a28142314321a4902130321042a7a1b582b39083a092b382a182b13281328032ba81a490a290438082302130321082b3b2839283a0839083a182a082b132813280322130321082b3b28321303210b398a298b98282302130 box27704_11_gram82_run0_eq (box27704_11_gram82_run32_eq)

def box27704_11_gram82 : Tree 12 := .close 46 0xa274a472a28142314321a4902130321042a7a1b582b39083a092b382a182b13281328032ba81a490a290438082302130321082b3b2839283a0839083a182a082b132813280322130321082b3b28321303210b398a298b98282302130
private theorem box27704_11_gram82_checked : box27704_11_gram82.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram56_right = true :=
  Tree.checkToFrom_close_eq box27704_11_gram82_run (by decide +kernel)

def box27704_11_gram56 : Tree 12 := .split 0 0x0 2 3 (89969325270949) box27704_11_gram57 box27704_11_gram82
theorem box27704_11_gram56_checked : box27704_11_gram56.checkToFrom row27704Orientation.signs (fun _ => false) box27704_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27704_11_gram56_run box27704_11_gram56_left_eq box27704_11_gram56_right_eq box27704_11_gram57_checked box27704_11_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
