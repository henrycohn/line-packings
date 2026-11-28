module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_10_gram559_run : box27686_10_gram558_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram558_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram558_left

private def box27686_10_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram558_left 0 0 1 10 (65692610834925) false).map Grid.toRows)
private def box27686_10_gram559_left : Option (Grid 12) := box27686_10_gram559_leftRows.map Grid.ofRows
private theorem box27686_10_gram559_left_eq : splitChild? row27686Orientation.signs box27686_10_gram558_left 0 0 1 10 (65692610834925) false = box27686_10_gram559_left := by decide +kernel

private def box27686_10_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram558_left 0 0 1 10 (65692610834925) true).map Grid.toRows)
private def box27686_10_gram559_right : Option (Grid 12) := box27686_10_gram559_rightRows.map Grid.ofRows
private theorem box27686_10_gram559_right_eq : splitChild? row27686Orientation.signs box27686_10_gram558_left 0 0 1 10 (65692610834925) true = box27686_10_gram559_right := by decide +kernel

private theorem box27686_10_gram560_run : box27686_10_gram559_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram559_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram559_left

private def box27686_10_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram559_left 0 0 3 7 (85603011320107) false).map Grid.toRows)
private def box27686_10_gram560_left : Option (Grid 12) := box27686_10_gram560_leftRows.map Grid.ofRows
private theorem box27686_10_gram560_left_eq : splitChild? row27686Orientation.signs box27686_10_gram559_left 0 0 3 7 (85603011320107) false = box27686_10_gram560_left := by decide +kernel

private def box27686_10_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram559_left 0 0 3 7 (85603011320107) true).map Grid.toRows)
private def box27686_10_gram560_right : Option (Grid 12) := box27686_10_gram560_rightRows.map Grid.ofRows
private theorem box27686_10_gram560_right_eq : splitChild? row27686Orientation.signs box27686_10_gram559_left 0 0 3 7 (85603011320107) true = box27686_10_gram560_right := by decide +kernel

private theorem box27686_10_gram561_run : box27686_10_gram560_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram560_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram560_left

private def box27686_10_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram560_left 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram561_left : Option (Grid 12) := box27686_10_gram561_leftRows.map Grid.ofRows
private theorem box27686_10_gram561_left_eq : splitChild? row27686Orientation.signs box27686_10_gram560_left 0 0 1 7 (-89047139133546) false = box27686_10_gram561_left := by decide +kernel

private def box27686_10_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram560_left 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram561_right : Option (Grid 12) := box27686_10_gram561_rightRows.map Grid.ofRows
private theorem box27686_10_gram561_right_eq : splitChild? row27686Orientation.signs box27686_10_gram560_left 0 0 1 7 (-89047139133546) true = box27686_10_gram561_right := by decide +kernel

private def box27686_10_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram561_left.bind (run row27686Orientation.signs 5 0x32102130327197317031))).map Grid.toRows)
private def box27686_10_gram562_run0 : Option (Grid 12) := box27686_10_gram562_run0Rows.map Grid.ofRows
private theorem box27686_10_gram562_run0_eq : (box27686_10_gram561_left.bind (run row27686Orientation.signs 5 0x32102130327197317031)) = box27686_10_gram562_run0 := by decide +kernel

private theorem box27686_10_gram562_run : box27686_10_gram561_left.bind (run row27686Orientation.signs 5 0x32102130327197317031) = box27686_10_gram562_run0 :=
  box27686_10_gram562_run0_eq

private def box27686_10_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram562_run0 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram562_left : Option (Grid 12) := box27686_10_gram562_leftRows.map Grid.ofRows
private theorem box27686_10_gram562_left_eq : splitChild? row27686Orientation.signs box27686_10_gram562_run0 0 0 1 10 (42338082536305) false = box27686_10_gram562_left := by decide +kernel

private def box27686_10_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram562_run0 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram562_right : Option (Grid 12) := box27686_10_gram562_rightRows.map Grid.ofRows
private theorem box27686_10_gram562_right_eq : splitChild? row27686Orientation.signs box27686_10_gram562_run0 0 0 1 10 (42338082536305) true = box27686_10_gram562_right := by decide +kernel

private def box27686_10_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram562_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471))).map Grid.toRows)
private def box27686_10_gram563_run0 : Option (Grid 12) := box27686_10_gram563_run0Rows.map Grid.ofRows
private theorem box27686_10_gram563_run0_eq : (box27686_10_gram562_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471)) = box27686_10_gram563_run0 := by decide +kernel

private theorem box27686_10_gram563_run : box27686_10_gram562_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471) = box27686_10_gram563_run0 :=
  box27686_10_gram563_run0_eq

def box27686_10_gram563 : Tree 12 := .close 6 0x8490983084a7807387a1a471
private theorem box27686_10_gram563_checked : box27686_10_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram562_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram563_run (by decide +kernel)

private def box27686_10_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram562_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_10_gram564_run0 : Option (Grid 12) := box27686_10_gram564_run0Rows.map Grid.ofRows
private theorem box27686_10_gram564_run0_eq : (box27686_10_gram562_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_10_gram564_run0 := by decide +kernel

private theorem box27686_10_gram564_run : box27686_10_gram562_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_10_gram564_run0 :=
  box27686_10_gram564_run0_eq

private def box27686_10_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram564_run0 0 0 3 7 (73581334389453) false).map Grid.toRows)
private def box27686_10_gram564_left : Option (Grid 12) := box27686_10_gram564_leftRows.map Grid.ofRows
private theorem box27686_10_gram564_left_eq : splitChild? row27686Orientation.signs box27686_10_gram564_run0 0 0 3 7 (73581334389453) false = box27686_10_gram564_left := by decide +kernel

private def box27686_10_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram564_run0 0 0 3 7 (73581334389453) true).map Grid.toRows)
private def box27686_10_gram564_right : Option (Grid 12) := box27686_10_gram564_rightRows.map Grid.ofRows
private theorem box27686_10_gram564_right_eq : splitChild? row27686Orientation.signs box27686_10_gram564_run0 0 0 3 7 (73581334389453) true = box27686_10_gram564_right := by decide +kernel

private def box27686_10_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram564_left.bind (run row27686Orientation.signs 3 0x974091737031))).map Grid.toRows)
private def box27686_10_gram565_run0 : Option (Grid 12) := box27686_10_gram565_run0Rows.map Grid.ofRows
private theorem box27686_10_gram565_run0_eq : (box27686_10_gram564_left.bind (run row27686Orientation.signs 3 0x974091737031)) = box27686_10_gram565_run0 := by decide +kernel

private theorem box27686_10_gram565_run : box27686_10_gram564_left.bind (run row27686Orientation.signs 3 0x974091737031) = box27686_10_gram565_run0 :=
  box27686_10_gram565_run0_eq

private def box27686_10_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram565_run0 0 0 1 10 (54015346685615) false).map Grid.toRows)
private def box27686_10_gram565_left : Option (Grid 12) := box27686_10_gram565_leftRows.map Grid.ofRows
private theorem box27686_10_gram565_left_eq : splitChild? row27686Orientation.signs box27686_10_gram565_run0 0 0 1 10 (54015346685615) false = box27686_10_gram565_left := by decide +kernel

private def box27686_10_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram565_run0 0 0 1 10 (54015346685615) true).map Grid.toRows)
private def box27686_10_gram565_right : Option (Grid 12) := box27686_10_gram565_rightRows.map Grid.ofRows
private theorem box27686_10_gram565_right_eq : splitChild? row27686Orientation.signs box27686_10_gram565_run0 0 0 1 10 (54015346685615) true = box27686_10_gram565_right := by decide +kernel

private def box27686_10_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram565_left.bind (run row27686Orientation.signs 5 0x8490983084a7807387a1))).map Grid.toRows)
private def box27686_10_gram566_run0 : Option (Grid 12) := box27686_10_gram566_run0Rows.map Grid.ofRows
private theorem box27686_10_gram566_run0_eq : (box27686_10_gram565_left.bind (run row27686Orientation.signs 5 0x8490983084a7807387a1)) = box27686_10_gram566_run0 := by decide +kernel

private theorem box27686_10_gram566_run : box27686_10_gram565_left.bind (run row27686Orientation.signs 5 0x8490983084a7807387a1) = box27686_10_gram566_run0 :=
  box27686_10_gram566_run0_eq

def box27686_10_gram566 : Tree 12 := .close 5 0x8490983084a7807387a1
private theorem box27686_10_gram566_checked : box27686_10_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram565_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram566_run (by decide +kernel)

private def box27686_10_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram565_right.bind (run row27686Orientation.signs 13 0x4310409884a78493807387a198714371435187a354a1a371a341))).map Grid.toRows)
private def box27686_10_gram567_run0 : Option (Grid 12) := box27686_10_gram567_run0Rows.map Grid.ofRows
private theorem box27686_10_gram567_run0_eq : (box27686_10_gram565_right.bind (run row27686Orientation.signs 13 0x4310409884a78493807387a198714371435187a354a1a371a341)) = box27686_10_gram567_run0 := by decide +kernel

private theorem box27686_10_gram567_run : box27686_10_gram565_right.bind (run row27686Orientation.signs 13 0x4310409884a78493807387a198714371435187a354a1a371a341) = box27686_10_gram567_run0 :=
  box27686_10_gram567_run0_eq

def box27686_10_gram567 : Tree 12 := .close 13 0x4310409884a78493807387a198714371435187a354a1a371a341
private theorem box27686_10_gram567_checked : box27686_10_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram565_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram567_run (by decide +kernel)

def box27686_10_gram565 : Tree 12 := .split 3 0x974091737031 1 10 (54015346685615) box27686_10_gram566 box27686_10_gram567
private theorem box27686_10_gram565_checked : box27686_10_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram564_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram565_run box27686_10_gram565_left_eq box27686_10_gram565_right_eq box27686_10_gram566_checked box27686_10_gram567_checked

private def box27686_10_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram564_right.bind (run row27686Orientation.signs 23 0x847287a184a1849098308493807387a282a142a1a271983082302130321081a78273217380734371327187317031))).map Grid.toRows)
private def box27686_10_gram568_run0 : Option (Grid 12) := box27686_10_gram568_run0Rows.map Grid.ofRows
private theorem box27686_10_gram568_run0_eq : (box27686_10_gram564_right.bind (run row27686Orientation.signs 23 0x847287a184a1849098308493807387a282a142a1a271983082302130321081a78273217380734371327187317031)) = box27686_10_gram568_run0 := by decide +kernel

private theorem box27686_10_gram568_run : box27686_10_gram564_right.bind (run row27686Orientation.signs 23 0x847287a184a1849098308493807387a282a142a1a271983082302130321081a78273217380734371327187317031) = box27686_10_gram568_run0 :=
  box27686_10_gram568_run0_eq

def box27686_10_gram568 : Tree 12 := .close 23 0x847287a184a1849098308493807387a282a142a1a271983082302130321081a78273217380734371327187317031
private theorem box27686_10_gram568_checked : box27686_10_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram564_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram568_run (by decide +kernel)

def box27686_10_gram564 : Tree 12 := .split 3 0x435154a1a471 3 7 (73581334389453) box27686_10_gram565 box27686_10_gram568
private theorem box27686_10_gram564_checked : box27686_10_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram562_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram564_run box27686_10_gram564_left_eq box27686_10_gram564_right_eq box27686_10_gram565_checked box27686_10_gram568_checked

def box27686_10_gram562 : Tree 12 := .split 5 0x32102130327197317031 1 10 (42338082536305) box27686_10_gram563 box27686_10_gram564
private theorem box27686_10_gram562_checked : box27686_10_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram561_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram562_run box27686_10_gram562_left_eq box27686_10_gram562_right_eq box27686_10_gram563_checked box27686_10_gram564_checked

private def box27686_10_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram561_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_10_gram569_run0 : Option (Grid 12) := box27686_10_gram569_run0Rows.map Grid.ofRows
private theorem box27686_10_gram569_run0_eq : (box27686_10_gram561_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_10_gram569_run0 := by decide +kernel

private theorem box27686_10_gram569_run : box27686_10_gram561_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_10_gram569_run0 :=
  box27686_10_gram569_run0_eq

private def box27686_10_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram569_run0 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram569_left : Option (Grid 12) := box27686_10_gram569_leftRows.map Grid.ofRows
private theorem box27686_10_gram569_left_eq : splitChild? row27686Orientation.signs box27686_10_gram569_run0 0 0 1 10 (42338082536305) false = box27686_10_gram569_left := by decide +kernel

private def box27686_10_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram569_run0 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram569_right : Option (Grid 12) := box27686_10_gram569_rightRows.map Grid.ofRows
private theorem box27686_10_gram569_right_eq : splitChild? row27686Orientation.signs box27686_10_gram569_run0 0 0 1 10 (42338082536305) true = box27686_10_gram569_right := by decide +kernel

private def box27686_10_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram569_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_10_gram570_run0 : Option (Grid 12) := box27686_10_gram570_run0Rows.map Grid.ofRows
private theorem box27686_10_gram570_run0_eq : (box27686_10_gram569_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_10_gram570_run0 := by decide +kernel

private theorem box27686_10_gram570_run : box27686_10_gram569_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_10_gram570_run0 :=
  box27686_10_gram570_run0_eq

def box27686_10_gram570 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_10_gram570_checked : box27686_10_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram569_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram570_run (by decide +kernel)

private def box27686_10_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram569_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_10_gram571_run0 : Option (Grid 12) := box27686_10_gram571_run0Rows.map Grid.ofRows
private theorem box27686_10_gram571_run0_eq : (box27686_10_gram569_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_10_gram571_run0 := by decide +kernel

private theorem box27686_10_gram571_run : box27686_10_gram569_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_10_gram571_run0 :=
  box27686_10_gram571_run0_eq

def box27686_10_gram571 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_10_gram571_checked : box27686_10_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram569_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram571_run (by decide +kernel)

def box27686_10_gram569 : Tree 12 := .split 2 0x84717031 1 10 (42338082536305) box27686_10_gram570 box27686_10_gram571
private theorem box27686_10_gram569_checked : box27686_10_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram561_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram569_run box27686_10_gram569_left_eq box27686_10_gram569_right_eq box27686_10_gram570_checked box27686_10_gram571_checked

def box27686_10_gram561 : Tree 12 := .split 0 0x0 1 7 (-89047139133546) box27686_10_gram562 box27686_10_gram569
private theorem box27686_10_gram561_checked : box27686_10_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram560_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram561_run box27686_10_gram561_left_eq box27686_10_gram561_right_eq box27686_10_gram562_checked box27686_10_gram569_checked

private theorem box27686_10_gram572_run : box27686_10_gram560_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram560_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram560_right

private def box27686_10_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram560_right 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram572_left : Option (Grid 12) := box27686_10_gram572_leftRows.map Grid.ofRows
private theorem box27686_10_gram572_left_eq : splitChild? row27686Orientation.signs box27686_10_gram560_right 0 0 1 7 (-89047139133546) false = box27686_10_gram572_left := by decide +kernel

private def box27686_10_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram560_right 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram572_right : Option (Grid 12) := box27686_10_gram572_rightRows.map Grid.ofRows
private theorem box27686_10_gram572_right_eq : splitChild? row27686Orientation.signs box27686_10_gram560_right 0 0 1 7 (-89047139133546) true = box27686_10_gram572_right := by decide +kernel

private def box27686_10_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram572_left.bind (run row27686Orientation.signs 3 0xa18787a18731))).map Grid.toRows)
private def box27686_10_gram573_run0 : Option (Grid 12) := box27686_10_gram573_run0Rows.map Grid.ofRows
private theorem box27686_10_gram573_run0_eq : (box27686_10_gram572_left.bind (run row27686Orientation.signs 3 0xa18787a18731)) = box27686_10_gram573_run0 := by decide +kernel

private theorem box27686_10_gram573_run : box27686_10_gram572_left.bind (run row27686Orientation.signs 3 0xa18787a18731) = box27686_10_gram573_run0 :=
  box27686_10_gram573_run0_eq

def box27686_10_gram573 : Tree 12 := .close 3 0xa18787a18731
private theorem box27686_10_gram573_checked : box27686_10_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram572_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram573_run (by decide +kernel)

private def box27686_10_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram572_right.bind (run row27686Orientation.signs 3 0x847187317031))).map Grid.toRows)
private def box27686_10_gram574_run0 : Option (Grid 12) := box27686_10_gram574_run0Rows.map Grid.ofRows
private theorem box27686_10_gram574_run0_eq : (box27686_10_gram572_right.bind (run row27686Orientation.signs 3 0x847187317031)) = box27686_10_gram574_run0 := by decide +kernel

private theorem box27686_10_gram574_run : box27686_10_gram572_right.bind (run row27686Orientation.signs 3 0x847187317031) = box27686_10_gram574_run0 :=
  box27686_10_gram574_run0_eq

private def box27686_10_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram574_run0 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram574_left : Option (Grid 12) := box27686_10_gram574_leftRows.map Grid.ofRows
private theorem box27686_10_gram574_left_eq : splitChild? row27686Orientation.signs box27686_10_gram574_run0 0 0 1 10 (42338082536305) false = box27686_10_gram574_left := by decide +kernel

private def box27686_10_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram574_run0 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram574_right : Option (Grid 12) := box27686_10_gram574_rightRows.map Grid.ofRows
private theorem box27686_10_gram574_right_eq : splitChild? row27686Orientation.signs box27686_10_gram574_run0 0 0 1 10 (42338082536305) true = box27686_10_gram574_right := by decide +kernel

private def box27686_10_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram574_left.bind (run row27686Orientation.signs 2 0xa18787a1))).map Grid.toRows)
private def box27686_10_gram575_run0 : Option (Grid 12) := box27686_10_gram575_run0Rows.map Grid.ofRows
private theorem box27686_10_gram575_run0_eq : (box27686_10_gram574_left.bind (run row27686Orientation.signs 2 0xa18787a1)) = box27686_10_gram575_run0 := by decide +kernel

private theorem box27686_10_gram575_run : box27686_10_gram574_left.bind (run row27686Orientation.signs 2 0xa18787a1) = box27686_10_gram575_run0 :=
  box27686_10_gram575_run0_eq

def box27686_10_gram575 : Tree 12 := .close 2 0xa18787a1
private theorem box27686_10_gram575_checked : box27686_10_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram574_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram575_run (by decide +kernel)

private def box27686_10_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram574_right.bind (run row27686Orientation.signs 6 0x8490984084a7807387a1a471))).map Grid.toRows)
private def box27686_10_gram576_run0 : Option (Grid 12) := box27686_10_gram576_run0Rows.map Grid.ofRows
private theorem box27686_10_gram576_run0_eq : (box27686_10_gram574_right.bind (run row27686Orientation.signs 6 0x8490984084a7807387a1a471)) = box27686_10_gram576_run0 := by decide +kernel

private theorem box27686_10_gram576_run : box27686_10_gram574_right.bind (run row27686Orientation.signs 6 0x8490984084a7807387a1a471) = box27686_10_gram576_run0 :=
  box27686_10_gram576_run0_eq

def box27686_10_gram576 : Tree 12 := .close 6 0x8490984084a7807387a1a471
private theorem box27686_10_gram576_checked : box27686_10_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram574_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram576_run (by decide +kernel)

def box27686_10_gram574 : Tree 12 := .split 3 0x847187317031 1 10 (42338082536305) box27686_10_gram575 box27686_10_gram576
private theorem box27686_10_gram574_checked : box27686_10_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram572_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram574_run box27686_10_gram574_left_eq box27686_10_gram574_right_eq box27686_10_gram575_checked box27686_10_gram576_checked

def box27686_10_gram572 : Tree 12 := .split 0 0x0 1 7 (-89047139133546) box27686_10_gram573 box27686_10_gram574
private theorem box27686_10_gram572_checked : box27686_10_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram560_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram572_run box27686_10_gram572_left_eq box27686_10_gram572_right_eq box27686_10_gram573_checked box27686_10_gram574_checked

def box27686_10_gram560 : Tree 12 := .split 0 0x0 3 7 (85603011320107) box27686_10_gram561 box27686_10_gram572
private theorem box27686_10_gram560_checked : box27686_10_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram559_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram560_run box27686_10_gram560_left_eq box27686_10_gram560_right_eq box27686_10_gram561_checked box27686_10_gram572_checked

private theorem box27686_10_gram577_run : box27686_10_gram559_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram559_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram559_right

private def box27686_10_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram559_right 0 0 3 7 (85603011320107) false).map Grid.toRows)
private def box27686_10_gram577_left : Option (Grid 12) := box27686_10_gram577_leftRows.map Grid.ofRows
private theorem box27686_10_gram577_left_eq : splitChild? row27686Orientation.signs box27686_10_gram559_right 0 0 3 7 (85603011320107) false = box27686_10_gram577_left := by decide +kernel

private def box27686_10_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram559_right 0 0 3 7 (85603011320107) true).map Grid.toRows)
private def box27686_10_gram577_right : Option (Grid 12) := box27686_10_gram577_rightRows.map Grid.ofRows
private theorem box27686_10_gram577_right_eq : splitChild? row27686Orientation.signs box27686_10_gram559_right 0 0 3 7 (85603011320107) true = box27686_10_gram577_right := by decide +kernel

private theorem box27686_10_gram578_run : box27686_10_gram577_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram577_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram577_left

private def box27686_10_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram577_left 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram578_left : Option (Grid 12) := box27686_10_gram578_leftRows.map Grid.ofRows
private theorem box27686_10_gram578_left_eq : splitChild? row27686Orientation.signs box27686_10_gram577_left 0 0 1 7 (-89047139133546) false = box27686_10_gram578_left := by decide +kernel

private def box27686_10_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram577_left 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram578_right : Option (Grid 12) := box27686_10_gram578_rightRows.map Grid.ofRows
private theorem box27686_10_gram578_right_eq : splitChild? row27686Orientation.signs box27686_10_gram577_left 0 0 1 7 (-89047139133546) true = box27686_10_gram578_right := by decide +kernel

private def box27686_10_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram578_left.bind (run row27686Orientation.signs 4 0x4371973187317031))).map Grid.toRows)
private def box27686_10_gram579_run0 : Option (Grid 12) := box27686_10_gram579_run0Rows.map Grid.ofRows
private theorem box27686_10_gram579_run0_eq : (box27686_10_gram578_left.bind (run row27686Orientation.signs 4 0x4371973187317031)) = box27686_10_gram579_run0 := by decide +kernel

private theorem box27686_10_gram579_run : box27686_10_gram578_left.bind (run row27686Orientation.signs 4 0x4371973187317031) = box27686_10_gram579_run0 :=
  box27686_10_gram579_run0_eq

private def box27686_10_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram579_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram579_left : Option (Grid 12) := box27686_10_gram579_leftRows.map Grid.ofRows
private theorem box27686_10_gram579_left_eq : splitChild? row27686Orientation.signs box27686_10_gram579_run0 0 0 1 10 (89047139133544) false = box27686_10_gram579_left := by decide +kernel

private def box27686_10_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram579_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram579_right : Option (Grid 12) := box27686_10_gram579_rightRows.map Grid.ofRows
private theorem box27686_10_gram579_right_eq : splitChild? row27686Orientation.signs box27686_10_gram579_run0 0 0 1 10 (89047139133544) true = box27686_10_gram579_right := by decide +kernel

private def box27686_10_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram579_left.bind (run row27686Orientation.signs 10 0xa341403143714351a051a941507375a154a1a471))).map Grid.toRows)
private def box27686_10_gram580_run0 : Option (Grid 12) := box27686_10_gram580_run0Rows.map Grid.ofRows
private theorem box27686_10_gram580_run0_eq : (box27686_10_gram579_left.bind (run row27686Orientation.signs 10 0xa341403143714351a051a941507375a154a1a471)) = box27686_10_gram580_run0 := by decide +kernel

private theorem box27686_10_gram580_run : box27686_10_gram579_left.bind (run row27686Orientation.signs 10 0xa341403143714351a051a941507375a154a1a471) = box27686_10_gram580_run0 :=
  box27686_10_gram580_run0_eq

private def box27686_10_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram580_run0 0 0 3 7 (73581334389453) false).map Grid.toRows)
private def box27686_10_gram580_left : Option (Grid 12) := box27686_10_gram580_leftRows.map Grid.ofRows
private theorem box27686_10_gram580_left_eq : splitChild? row27686Orientation.signs box27686_10_gram580_run0 0 0 3 7 (73581334389453) false = box27686_10_gram580_left := by decide +kernel

private def box27686_10_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram580_run0 0 0 3 7 (73581334389453) true).map Grid.toRows)
private def box27686_10_gram580_right : Option (Grid 12) := box27686_10_gram580_rightRows.map Grid.ofRows
private theorem box27686_10_gram580_right_eq : splitChild? row27686Orientation.signs box27686_10_gram580_run0 0 0 3 7 (73581334389453) true = box27686_10_gram580_right := by decide +kernel

private def box27686_10_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram580_left.bind (run row27686Orientation.signs 15 0x90a8a983807387a1a341a940984084a787a38493a0738073a37143717031))).map Grid.toRows)
private def box27686_10_gram581_run0 : Option (Grid 12) := box27686_10_gram581_run0Rows.map Grid.ofRows
private theorem box27686_10_gram581_run0_eq : (box27686_10_gram580_left.bind (run row27686Orientation.signs 15 0x90a8a983807387a1a341a940984084a787a38493a0738073a37143717031)) = box27686_10_gram581_run0 := by decide +kernel

private theorem box27686_10_gram581_run : box27686_10_gram580_left.bind (run row27686Orientation.signs 15 0x90a8a983807387a1a341a940984084a787a38493a0738073a37143717031) = box27686_10_gram581_run0 :=
  box27686_10_gram581_run0_eq

def box27686_10_gram581 : Tree 12 := .close 15 0x90a8a983807387a1a341a940984084a787a38493a0738073a37143717031
private theorem box27686_10_gram581_checked : box27686_10_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram580_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram581_run (by decide +kernel)

private def box27686_10_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram580_right.bind (run row27686Orientation.signs 15 0x409884a79087807387a18431403187a097409830a0738073437187317031))).map Grid.toRows)
private def box27686_10_gram582_run0 : Option (Grid 12) := box27686_10_gram582_run0Rows.map Grid.ofRows
private theorem box27686_10_gram582_run0_eq : (box27686_10_gram580_right.bind (run row27686Orientation.signs 15 0x409884a79087807387a18431403187a097409830a0738073437187317031)) = box27686_10_gram582_run0 := by decide +kernel

private theorem box27686_10_gram582_run : box27686_10_gram580_right.bind (run row27686Orientation.signs 15 0x409884a79087807387a18431403187a097409830a0738073437187317031) = box27686_10_gram582_run0 :=
  box27686_10_gram582_run0_eq

def box27686_10_gram582 : Tree 12 := .close 15 0x409884a79087807387a18431403187a097409830a0738073437187317031
private theorem box27686_10_gram582_checked : box27686_10_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram580_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram582_run (by decide +kernel)

def box27686_10_gram580 : Tree 12 := .split 10 0xa341403143714351a051a941507375a154a1a471 3 7 (73581334389453) box27686_10_gram581 box27686_10_gram582
private theorem box27686_10_gram580_checked : box27686_10_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram579_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram580_run box27686_10_gram580_left_eq box27686_10_gram580_right_eq box27686_10_gram581_checked box27686_10_gram582_checked

private def box27686_10_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram579_right.bind (run row27686Orientation.signs 9 0xa34140314351a051a941507375a154a1a471))).map Grid.toRows)
private def box27686_10_gram583_run0 : Option (Grid 12) := box27686_10_gram583_run0Rows.map Grid.ofRows
private theorem box27686_10_gram583_run0_eq : (box27686_10_gram579_right.bind (run row27686Orientation.signs 9 0xa34140314351a051a941507375a154a1a471)) = box27686_10_gram583_run0 := by decide +kernel

private theorem box27686_10_gram583_run : box27686_10_gram579_right.bind (run row27686Orientation.signs 9 0xa34140314351a051a941507375a154a1a471) = box27686_10_gram583_run0 :=
  box27686_10_gram583_run0_eq

private def box27686_10_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram583_run0 0 0 3 7 (73581334389453) false).map Grid.toRows)
private def box27686_10_gram583_left : Option (Grid 12) := box27686_10_gram583_leftRows.map Grid.ofRows
private theorem box27686_10_gram583_left_eq : splitChild? row27686Orientation.signs box27686_10_gram583_run0 0 0 3 7 (73581334389453) false = box27686_10_gram583_left := by decide +kernel

private def box27686_10_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram583_run0 0 0 3 7 (73581334389453) true).map Grid.toRows)
private def box27686_10_gram583_right : Option (Grid 12) := box27686_10_gram583_rightRows.map Grid.ofRows
private theorem box27686_10_gram583_right_eq : splitChild? row27686Orientation.signs box27686_10_gram583_run0 0 0 3 7 (73581334389453) true = box27686_10_gram583_right := by decide +kernel

private def box27686_10_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram583_left.bind (run row27686Orientation.signs 28 0x71a881a487a38793849384a1a481a34198a084a0a49084908493a9838073a9409840974084a787a38493a073a34140319830807343717031))).map Grid.toRows)
private def box27686_10_gram584_run0 : Option (Grid 12) := box27686_10_gram584_run0Rows.map Grid.ofRows
private theorem box27686_10_gram584_run0_eq : (box27686_10_gram583_left.bind (run row27686Orientation.signs 28 0x71a881a487a38793849384a1a481a34198a084a0a49084908493a9838073a9409840974084a787a38493a073a34140319830807343717031)) = box27686_10_gram584_run0 := by decide +kernel

private theorem box27686_10_gram584_run : box27686_10_gram583_left.bind (run row27686Orientation.signs 28 0x71a881a487a38793849384a1a481a34198a084a0a49084908493a9838073a9409840974084a787a38493a073a34140319830807343717031) = box27686_10_gram584_run0 :=
  box27686_10_gram584_run0_eq

def box27686_10_gram584 : Tree 12 := .close 28 0x71a881a487a38793849384a1a481a34198a084a0a49084908493a9838073a9409840974084a787a38493a073a34140319830807343717031
private theorem box27686_10_gram584_checked : box27686_10_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram583_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram584_run (by decide +kernel)

private def box27686_10_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram583_right.bind (run row27686Orientation.signs 20 0x9074978390839873807387a19841403187a084a09840974084a784939173a0738073437187317031))).map Grid.toRows)
private def box27686_10_gram585_run0 : Option (Grid 12) := box27686_10_gram585_run0Rows.map Grid.ofRows
private theorem box27686_10_gram585_run0_eq : (box27686_10_gram583_right.bind (run row27686Orientation.signs 20 0x9074978390839873807387a19841403187a084a09840974084a784939173a0738073437187317031)) = box27686_10_gram585_run0 := by decide +kernel

private theorem box27686_10_gram585_run : box27686_10_gram583_right.bind (run row27686Orientation.signs 20 0x9074978390839873807387a19841403187a084a09840974084a784939173a0738073437187317031) = box27686_10_gram585_run0 :=
  box27686_10_gram585_run0_eq

def box27686_10_gram585 : Tree 12 := .close 20 0x9074978390839873807387a19841403187a084a09840974084a784939173a0738073437187317031
private theorem box27686_10_gram585_checked : box27686_10_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram583_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram585_run (by decide +kernel)

def box27686_10_gram583 : Tree 12 := .split 9 0xa34140314351a051a941507375a154a1a471 3 7 (73581334389453) box27686_10_gram584 box27686_10_gram585
private theorem box27686_10_gram583_checked : box27686_10_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram579_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram583_run box27686_10_gram583_left_eq box27686_10_gram583_right_eq box27686_10_gram584_checked box27686_10_gram585_checked

def box27686_10_gram579 : Tree 12 := .split 4 0x4371973187317031 1 10 (89047139133544) box27686_10_gram580 box27686_10_gram583
private theorem box27686_10_gram579_checked : box27686_10_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram578_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram579_run box27686_10_gram579_left_eq box27686_10_gram579_right_eq box27686_10_gram580_checked box27686_10_gram583_checked

private def box27686_10_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram578_right.bind (run row27686Orientation.signs 3 0xa941a4717031))).map Grid.toRows)
private def box27686_10_gram586_run0 : Option (Grid 12) := box27686_10_gram586_run0Rows.map Grid.ofRows
private theorem box27686_10_gram586_run0_eq : (box27686_10_gram578_right.bind (run row27686Orientation.signs 3 0xa941a4717031)) = box27686_10_gram586_run0 := by decide +kernel

private theorem box27686_10_gram586_run : box27686_10_gram578_right.bind (run row27686Orientation.signs 3 0xa941a4717031) = box27686_10_gram586_run0 :=
  box27686_10_gram586_run0_eq

private def box27686_10_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram586_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram586_left : Option (Grid 12) := box27686_10_gram586_leftRows.map Grid.ofRows
private theorem box27686_10_gram586_left_eq : splitChild? row27686Orientation.signs box27686_10_gram586_run0 0 0 1 10 (89047139133544) false = box27686_10_gram586_left := by decide +kernel

private def box27686_10_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram586_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram586_right : Option (Grid 12) := box27686_10_gram586_rightRows.map Grid.ofRows
private theorem box27686_10_gram586_right_eq : splitChild? row27686Orientation.signs box27686_10_gram586_run0 0 0 1 10 (89047139133544) true = box27686_10_gram586_right := by decide +kernel

private def box27686_10_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram586_left.bind (run row27686Orientation.signs 13 0x81748490984084a7807387a187a3a34184934371435154a1a471))).map Grid.toRows)
private def box27686_10_gram587_run0 : Option (Grid 12) := box27686_10_gram587_run0Rows.map Grid.ofRows
private theorem box27686_10_gram587_run0_eq : (box27686_10_gram586_left.bind (run row27686Orientation.signs 13 0x81748490984084a7807387a187a3a34184934371435154a1a471)) = box27686_10_gram587_run0 := by decide +kernel

private theorem box27686_10_gram587_run : box27686_10_gram586_left.bind (run row27686Orientation.signs 13 0x81748490984084a7807387a187a3a34184934371435154a1a471) = box27686_10_gram587_run0 :=
  box27686_10_gram587_run0_eq

def box27686_10_gram587 : Tree 12 := .close 13 0x81748490984084a7807387a187a3a34184934371435154a1a471
private theorem box27686_10_gram587_checked : box27686_10_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram586_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram587_run (by decide +kernel)

private def box27686_10_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram586_right.bind (run row27686Orientation.signs 3 0x435175a154a1))).map Grid.toRows)
private def box27686_10_gram588_run0 : Option (Grid 12) := box27686_10_gram588_run0Rows.map Grid.ofRows
private theorem box27686_10_gram588_run0_eq : (box27686_10_gram586_right.bind (run row27686Orientation.signs 3 0x435175a154a1)) = box27686_10_gram588_run0 := by decide +kernel

private theorem box27686_10_gram588_run : box27686_10_gram586_right.bind (run row27686Orientation.signs 3 0x435175a154a1) = box27686_10_gram588_run0 :=
  box27686_10_gram588_run0_eq

private def box27686_10_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram588_run0 0 0 3 7 (73581334389453) false).map Grid.toRows)
private def box27686_10_gram588_left : Option (Grid 12) := box27686_10_gram588_leftRows.map Grid.ofRows
private theorem box27686_10_gram588_left_eq : splitChild? row27686Orientation.signs box27686_10_gram588_run0 0 0 3 7 (73581334389453) false = box27686_10_gram588_left := by decide +kernel

private def box27686_10_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram588_run0 0 0 3 7 (73581334389453) true).map Grid.toRows)
private def box27686_10_gram588_right : Option (Grid 12) := box27686_10_gram588_rightRows.map Grid.ofRows
private theorem box27686_10_gram588_right_eq : splitChild? row27686Orientation.signs box27686_10_gram588_run0 0 0 3 7 (73581334389453) true = box27686_10_gram588_right := by decide +kernel

private def box27686_10_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram588_left.bind (run row27686Orientation.signs 18 0x81a771848174874184a084909830a073807387a1a051403187a384935073a37143717031))).map Grid.toRows)
private def box27686_10_gram589_run0 : Option (Grid 12) := box27686_10_gram589_run0Rows.map Grid.ofRows
private theorem box27686_10_gram589_run0_eq : (box27686_10_gram588_left.bind (run row27686Orientation.signs 18 0x81a771848174874184a084909830a073807387a1a051403187a384935073a37143717031)) = box27686_10_gram589_run0 := by decide +kernel

private theorem box27686_10_gram589_run : box27686_10_gram588_left.bind (run row27686Orientation.signs 18 0x81a771848174874184a084909830a073807387a1a051403187a384935073a37143717031) = box27686_10_gram589_run0 :=
  box27686_10_gram589_run0_eq

def box27686_10_gram589 : Tree 12 := .close 18 0x81a771848174874184a084909830a073807387a1a051403187a384935073a37143717031
private theorem box27686_10_gram589_checked : box27686_10_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram588_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram589_run (by decide +kernel)

private def box27686_10_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram588_right.bind (run row27686Orientation.signs 6 0x98308073a05187a35073a371))).map Grid.toRows)
private def box27686_10_gram590_run0 : Option (Grid 12) := box27686_10_gram590_run0Rows.map Grid.ofRows
private theorem box27686_10_gram590_run0_eq : (box27686_10_gram588_right.bind (run row27686Orientation.signs 6 0x98308073a05187a35073a371)) = box27686_10_gram590_run0 := by decide +kernel

private theorem box27686_10_gram590_run : box27686_10_gram588_right.bind (run row27686Orientation.signs 6 0x98308073a05187a35073a371) = box27686_10_gram590_run0 :=
  box27686_10_gram590_run0_eq

private def box27686_10_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram590_run0 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram590_left : Option (Grid 12) := box27686_10_gram590_leftRows.map Grid.ofRows
private theorem box27686_10_gram590_left_eq : splitChild? row27686Orientation.signs box27686_10_gram590_run0 0 0 1 7 (-77369874984236) false = box27686_10_gram590_left := by decide +kernel

private def box27686_10_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram590_run0 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram590_right : Option (Grid 12) := box27686_10_gram590_rightRows.map Grid.ofRows
private theorem box27686_10_gram590_right_eq : splitChild? row27686Orientation.signs box27686_10_gram590_run0 0 0 1 7 (-77369874984236) true = box27686_10_gram590_right := by decide +kernel

private def box27686_10_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram590_left.bind (run row27686Orientation.signs 11 0x8174849387a1984084a787a38493a471a37143718731))).map Grid.toRows)
private def box27686_10_gram591_run0 : Option (Grid 12) := box27686_10_gram591_run0Rows.map Grid.ofRows
private theorem box27686_10_gram591_run0_eq : (box27686_10_gram590_left.bind (run row27686Orientation.signs 11 0x8174849387a1984084a787a38493a471a37143718731)) = box27686_10_gram591_run0 := by decide +kernel

private theorem box27686_10_gram591_run : box27686_10_gram590_left.bind (run row27686Orientation.signs 11 0x8174849387a1984084a787a38493a471a37143718731) = box27686_10_gram591_run0 :=
  box27686_10_gram591_run0_eq

def box27686_10_gram591 : Tree 12 := .close 11 0x8174849387a1984084a787a38493a471a37143718731
private theorem box27686_10_gram591_checked : box27686_10_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram590_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram591_run (by decide +kernel)

private def box27686_10_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram590_right.bind (run row27686Orientation.signs 19 0xa0848493807387a1847198a084a0a940984084a787a38493a983a0738073a471a37143717031))).map Grid.toRows)
private def box27686_10_gram592_run0 : Option (Grid 12) := box27686_10_gram592_run0Rows.map Grid.ofRows
private theorem box27686_10_gram592_run0_eq : (box27686_10_gram590_right.bind (run row27686Orientation.signs 19 0xa0848493807387a1847198a084a0a940984084a787a38493a983a0738073a471a37143717031)) = box27686_10_gram592_run0 := by decide +kernel

private theorem box27686_10_gram592_run : box27686_10_gram590_right.bind (run row27686Orientation.signs 19 0xa0848493807387a1847198a084a0a940984084a787a38493a983a0738073a471a37143717031) = box27686_10_gram592_run0 :=
  box27686_10_gram592_run0_eq

def box27686_10_gram592 : Tree 12 := .close 19 0xa0848493807387a1847198a084a0a940984084a787a38493a983a0738073a471a37143717031
private theorem box27686_10_gram592_checked : box27686_10_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram590_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram592_run (by decide +kernel)

def box27686_10_gram590 : Tree 12 := .split 6 0x98308073a05187a35073a371 1 7 (-77369874984236) box27686_10_gram591 box27686_10_gram592
private theorem box27686_10_gram590_checked : box27686_10_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram588_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram590_run box27686_10_gram590_left_eq box27686_10_gram590_right_eq box27686_10_gram591_checked box27686_10_gram592_checked

def box27686_10_gram588 : Tree 12 := .split 3 0x435175a154a1 3 7 (73581334389453) box27686_10_gram589 box27686_10_gram590
private theorem box27686_10_gram588_checked : box27686_10_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram586_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram588_run box27686_10_gram588_left_eq box27686_10_gram588_right_eq box27686_10_gram589_checked box27686_10_gram590_checked

def box27686_10_gram586 : Tree 12 := .split 3 0xa941a4717031 1 10 (89047139133544) box27686_10_gram587 box27686_10_gram588
private theorem box27686_10_gram586_checked : box27686_10_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram578_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram586_run box27686_10_gram586_left_eq box27686_10_gram586_right_eq box27686_10_gram587_checked box27686_10_gram588_checked

def box27686_10_gram578 : Tree 12 := .split 0 0x0 1 7 (-89047139133546) box27686_10_gram579 box27686_10_gram586
private theorem box27686_10_gram578_checked : box27686_10_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram577_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram578_run box27686_10_gram578_left_eq box27686_10_gram578_right_eq box27686_10_gram579_checked box27686_10_gram586_checked

private theorem box27686_10_gram593_run : box27686_10_gram577_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram577_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram577_right

private def box27686_10_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram577_right 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram593_left : Option (Grid 12) := box27686_10_gram593_leftRows.map Grid.ofRows
private theorem box27686_10_gram593_left_eq : splitChild? row27686Orientation.signs box27686_10_gram577_right 0 0 1 7 (-89047139133546) false = box27686_10_gram593_left := by decide +kernel

private def box27686_10_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram577_right 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram593_right : Option (Grid 12) := box27686_10_gram593_rightRows.map Grid.ofRows
private theorem box27686_10_gram593_right_eq : splitChild? row27686Orientation.signs box27686_10_gram577_right 0 0 1 7 (-89047139133546) true = box27686_10_gram593_right := by decide +kernel

private def box27686_10_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram593_left.bind (run row27686Orientation.signs 32 0xa980a940984090a840a880a4a084a983807387a282a1a27184a0a4908490a94021308273a073807370324031a32198a087a0321084a7a983a0734351a321a94098302130321084935471a271a051a941823021303210a2732173a0738073507375a1a471a3714371327187317031))).map Grid.toRows)
private def box27686_10_gram594_run0 : Option (Grid 12) := box27686_10_gram594_run0Rows.map Grid.ofRows
private theorem box27686_10_gram594_run0_eq : (box27686_10_gram593_left.bind (run row27686Orientation.signs 32 0xa980a940984090a840a880a4a084a983807387a282a1a27184a0a4908490a94021308273a073807370324031a32198a087a0321084a7a983a0734351a321a94098302130321084935471a271a051a941823021303210a2732173a0738073507375a1a471a3714371327187317031)) = box27686_10_gram594_run0 := by decide +kernel

private def box27686_10_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram594_run0.bind (run row27686Orientation.signs 23 0xa980a940984090a840a880a4a084a983807387a282a1a27184a0a4908490a94021308273a073807370324031a321))).map Grid.toRows)
private def box27686_10_gram594_run32 : Option (Grid 12) := box27686_10_gram594_run32Rows.map Grid.ofRows
private theorem box27686_10_gram594_run32_eq : (box27686_10_gram594_run0.bind (run row27686Orientation.signs 23 0xa980a940984090a840a880a4a084a983807387a282a1a27184a0a4908490a94021308273a073807370324031a321)) = box27686_10_gram594_run32 := by decide +kernel

private theorem box27686_10_gram594_run : box27686_10_gram593_left.bind (run row27686Orientation.signs 55 0xa980a940984090a840a880a4a084a983807387a282a1a27184a0a4908490a94021308273a073807370324031a32198a087a0321084a7a983a0734351a321a94098302130321084935471a271a051a941823021303210a2732173a0738073507375a1a471a3714371327187317031) = box27686_10_gram594_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa980a940984090a840a880a4a084a983807387a282a1a27184a0a4908490a94021308273a073807370324031a32198a087a0321084a7a983a0734351a321a94098302130321084935471a271a051a941823021303210a2732173a0738073507375a1a471a3714371327187317031 box27686_10_gram594_run0_eq (box27686_10_gram594_run32_eq)

def box27686_10_gram594 : Tree 12 := .close 55 0xa980a940984090a840a880a4a084a983807387a282a1a27184a0a4908490a94021308273a073807370324031a32198a087a0321084a7a983a0734351a321a94098302130321084935471a271a051a941823021303210a2732173a0738073507375a1a471a3714371327187317031
private theorem box27686_10_gram594_checked : box27686_10_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram593_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram594_run (by decide +kernel)

private def box27686_10_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram593_right.bind (run row27686Orientation.signs 4 0x8073437187317031))).map Grid.toRows)
private def box27686_10_gram595_run0 : Option (Grid 12) := box27686_10_gram595_run0Rows.map Grid.ofRows
private theorem box27686_10_gram595_run0_eq : (box27686_10_gram593_right.bind (run row27686Orientation.signs 4 0x8073437187317031)) = box27686_10_gram595_run0 := by decide +kernel

private theorem box27686_10_gram595_run : box27686_10_gram593_right.bind (run row27686Orientation.signs 4 0x8073437187317031) = box27686_10_gram595_run0 :=
  box27686_10_gram595_run0_eq

private def box27686_10_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram595_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram595_left : Option (Grid 12) := box27686_10_gram595_leftRows.map Grid.ofRows
private theorem box27686_10_gram595_left_eq : splitChild? row27686Orientation.signs box27686_10_gram595_run0 0 0 1 10 (89047139133544) false = box27686_10_gram595_left := by decide +kernel

private def box27686_10_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram595_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram595_right : Option (Grid 12) := box27686_10_gram595_rightRows.map Grid.ofRows
private theorem box27686_10_gram595_right_eq : splitChild? row27686Orientation.signs box27686_10_gram595_run0 0 0 1 10 (89047139133544) true = box27686_10_gram595_right := by decide +kernel

private def box27686_10_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram595_left.bind (run row27686Orientation.signs 13 0x984084934031984084934351a051a94184a7507375a154a1a471))).map Grid.toRows)
private def box27686_10_gram596_run0 : Option (Grid 12) := box27686_10_gram596_run0Rows.map Grid.ofRows
private theorem box27686_10_gram596_run0_eq : (box27686_10_gram595_left.bind (run row27686Orientation.signs 13 0x984084934031984084934351a051a94184a7507375a154a1a471)) = box27686_10_gram596_run0 := by decide +kernel

private theorem box27686_10_gram596_run : box27686_10_gram595_left.bind (run row27686Orientation.signs 13 0x984084934031984084934351a051a94184a7507375a154a1a471) = box27686_10_gram596_run0 :=
  box27686_10_gram596_run0_eq

private def box27686_10_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram596_run0 0 0 3 7 (97624688250760) false).map Grid.toRows)
private def box27686_10_gram596_left : Option (Grid 12) := box27686_10_gram596_leftRows.map Grid.ofRows
private theorem box27686_10_gram596_left_eq : splitChild? row27686Orientation.signs box27686_10_gram596_run0 0 0 3 7 (97624688250760) false = box27686_10_gram596_left := by decide +kernel

private def box27686_10_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram596_run0 0 0 3 7 (97624688250760) true).map Grid.toRows)
private def box27686_10_gram596_right : Option (Grid 12) := box27686_10_gram596_rightRows.map Grid.ofRows
private theorem box27686_10_gram596_right_eq : splitChild? row27686Orientation.signs box27686_10_gram596_run0 0 0 3 7 (97624688250760) true = box27686_10_gram596_right := by decide +kernel

private def box27686_10_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram596_left.bind (run row27686Orientation.signs 17 0x817484938473817387a198a0a940984084a787a38493a983a0738073a37143717031))).map Grid.toRows)
private def box27686_10_gram597_run0 : Option (Grid 12) := box27686_10_gram597_run0Rows.map Grid.ofRows
private theorem box27686_10_gram597_run0_eq : (box27686_10_gram596_left.bind (run row27686Orientation.signs 17 0x817484938473817387a198a0a940984084a787a38493a983a0738073a37143717031)) = box27686_10_gram597_run0 := by decide +kernel

private theorem box27686_10_gram597_run : box27686_10_gram596_left.bind (run row27686Orientation.signs 17 0x817484938473817387a198a0a940984084a787a38493a983a0738073a37143717031) = box27686_10_gram597_run0 :=
  box27686_10_gram597_run0_eq

def box27686_10_gram597 : Tree 12 := .close 17 0x817484938473817387a198a0a940984084a787a38493a983a0738073a37143717031
private theorem box27686_10_gram597_checked : box27686_10_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram596_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram597_run (by decide +kernel)

private def box27686_10_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram596_right.bind (run row27686Orientation.signs 12 0x8174817387a187a084a084908493a0738073a37143717031))).map Grid.toRows)
private def box27686_10_gram598_run0 : Option (Grid 12) := box27686_10_gram598_run0Rows.map Grid.ofRows
private theorem box27686_10_gram598_run0_eq : (box27686_10_gram596_right.bind (run row27686Orientation.signs 12 0x8174817387a187a084a084908493a0738073a37143717031)) = box27686_10_gram598_run0 := by decide +kernel

private theorem box27686_10_gram598_run : box27686_10_gram596_right.bind (run row27686Orientation.signs 12 0x8174817387a187a084a084908493a0738073a37143717031) = box27686_10_gram598_run0 :=
  box27686_10_gram598_run0_eq

def box27686_10_gram598 : Tree 12 := .close 12 0x8174817387a187a084a084908493a0738073a37143717031
private theorem box27686_10_gram598_checked : box27686_10_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram596_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram598_run (by decide +kernel)

def box27686_10_gram596 : Tree 12 := .split 13 0x984084934031984084934351a051a94184a7507375a154a1a471 3 7 (97624688250760) box27686_10_gram597 box27686_10_gram598
private theorem box27686_10_gram596_checked : box27686_10_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram595_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram596_run box27686_10_gram596_left_eq box27686_10_gram596_right_eq box27686_10_gram597_checked box27686_10_gram598_checked

private def box27686_10_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram595_right.bind (run row27686Orientation.signs 9 0x40314351a051a94184a7507375a154a1a471))).map Grid.toRows)
private def box27686_10_gram599_run0 : Option (Grid 12) := box27686_10_gram599_run0Rows.map Grid.ofRows
private theorem box27686_10_gram599_run0_eq : (box27686_10_gram595_right.bind (run row27686Orientation.signs 9 0x40314351a051a94184a7507375a154a1a471)) = box27686_10_gram599_run0 := by decide +kernel

private theorem box27686_10_gram599_run : box27686_10_gram595_right.bind (run row27686Orientation.signs 9 0x40314351a051a94184a7507375a154a1a471) = box27686_10_gram599_run0 :=
  box27686_10_gram599_run0_eq

private def box27686_10_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram599_run0 0 0 3 7 (97624688250760) false).map Grid.toRows)
private def box27686_10_gram599_left : Option (Grid 12) := box27686_10_gram599_leftRows.map Grid.ofRows
private theorem box27686_10_gram599_left_eq : splitChild? row27686Orientation.signs box27686_10_gram599_run0 0 0 3 7 (97624688250760) false = box27686_10_gram599_left := by decide +kernel

private def box27686_10_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram599_run0 0 0 3 7 (97624688250760) true).map Grid.toRows)
private def box27686_10_gram599_right : Option (Grid 12) := box27686_10_gram599_rightRows.map Grid.ofRows
private theorem box27686_10_gram599_right_eq : splitChild? row27686Orientation.signs box27686_10_gram599_run0 0 0 3 7 (97624688250760) true = box27686_10_gram599_right := by decide +kernel

private def box27686_10_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram599_left.bind (run row27686Orientation.signs 11 0x84a0a94098408493403184a0a0738073a37143717031))).map Grid.toRows)
private def box27686_10_gram600_run0 : Option (Grid 12) := box27686_10_gram600_run0Rows.map Grid.ofRows
private theorem box27686_10_gram600_run0_eq : (box27686_10_gram599_left.bind (run row27686Orientation.signs 11 0x84a0a94098408493403184a0a0738073a37143717031)) = box27686_10_gram600_run0 := by decide +kernel

private theorem box27686_10_gram600_run : box27686_10_gram599_left.bind (run row27686Orientation.signs 11 0x84a0a94098408493403184a0a0738073a37143717031) = box27686_10_gram600_run0 :=
  box27686_10_gram600_run0_eq

private def box27686_10_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram600_run0 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram600_left : Option (Grid 12) := box27686_10_gram600_leftRows.map Grid.ofRows
private theorem box27686_10_gram600_left_eq : splitChild? row27686Orientation.signs box27686_10_gram600_run0 0 0 1 7 (-77369874984236) false = box27686_10_gram600_left := by decide +kernel

private def box27686_10_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram600_run0 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram600_right : Option (Grid 12) := box27686_10_gram600_rightRows.map Grid.ofRows
private theorem box27686_10_gram600_right_eq : splitChild? row27686Orientation.signs box27686_10_gram600_run0 0 0 1 7 (-77369874984236) true = box27686_10_gram600_right := by decide +kernel

private def box27686_10_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram600_left.bind (run row27686Orientation.signs 18 0x98409830843040a984a790a480a4a094a08487a38493a9838073a471a371437187317031))).map Grid.toRows)
private def box27686_10_gram601_run0 : Option (Grid 12) := box27686_10_gram601_run0Rows.map Grid.ofRows
private theorem box27686_10_gram601_run0_eq : (box27686_10_gram600_left.bind (run row27686Orientation.signs 18 0x98409830843040a984a790a480a4a094a08487a38493a9838073a471a371437187317031)) = box27686_10_gram601_run0 := by decide +kernel

private theorem box27686_10_gram601_run : box27686_10_gram600_left.bind (run row27686Orientation.signs 18 0x98409830843040a984a790a480a4a094a08487a38493a9838073a471a371437187317031) = box27686_10_gram601_run0 :=
  box27686_10_gram601_run0_eq

def box27686_10_gram601 : Tree 12 := .close 18 0x98409830843040a984a790a480a4a094a08487a38493a9838073a471a371437187317031
private theorem box27686_10_gram601_checked : box27686_10_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram600_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram601_run (by decide +kernel)

private def box27686_10_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram600_right.bind (run row27686Orientation.signs 8 0x87a1873080a4849381939143a4714371))).map Grid.toRows)
private def box27686_10_gram602_run0 : Option (Grid 12) := box27686_10_gram602_run0Rows.map Grid.ofRows
private theorem box27686_10_gram602_run0_eq : (box27686_10_gram600_right.bind (run row27686Orientation.signs 8 0x87a1873080a4849381939143a4714371)) = box27686_10_gram602_run0 := by decide +kernel

private theorem box27686_10_gram602_run : box27686_10_gram600_right.bind (run row27686Orientation.signs 8 0x87a1873080a4849381939143a4714371) = box27686_10_gram602_run0 :=
  box27686_10_gram602_run0_eq

def box27686_10_gram602 : Tree 12 := .close 8 0x87a1873080a4849381939143a4714371
private theorem box27686_10_gram602_checked : box27686_10_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram600_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram602_run (by decide +kernel)

def box27686_10_gram600 : Tree 12 := .split 11 0x84a0a94098408493403184a0a0738073a37143717031 1 7 (-77369874984236) box27686_10_gram601 box27686_10_gram602
private theorem box27686_10_gram600_checked : box27686_10_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram599_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram600_run box27686_10_gram600_left_eq box27686_10_gram600_right_eq box27686_10_gram601_checked box27686_10_gram602_checked

private def box27686_10_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram599_right.bind (run row27686Orientation.signs 16 0x917497839183817387a198a087a0a940984084939173a0738073a37143717031))).map Grid.toRows)
private def box27686_10_gram603_run0 : Option (Grid 12) := box27686_10_gram603_run0Rows.map Grid.ofRows
private theorem box27686_10_gram603_run0_eq : (box27686_10_gram599_right.bind (run row27686Orientation.signs 16 0x917497839183817387a198a087a0a940984084939173a0738073a37143717031)) = box27686_10_gram603_run0 := by decide +kernel

private theorem box27686_10_gram603_run : box27686_10_gram599_right.bind (run row27686Orientation.signs 16 0x917497839183817387a198a087a0a940984084939173a0738073a37143717031) = box27686_10_gram603_run0 :=
  box27686_10_gram603_run0_eq

def box27686_10_gram603 : Tree 12 := .close 16 0x917497839183817387a198a087a0a940984084939173a0738073a37143717031
private theorem box27686_10_gram603_checked : box27686_10_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram599_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram603_run (by decide +kernel)

def box27686_10_gram599 : Tree 12 := .split 9 0x40314351a051a94184a7507375a154a1a471 3 7 (97624688250760) box27686_10_gram600 box27686_10_gram603
private theorem box27686_10_gram599_checked : box27686_10_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram595_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram599_run box27686_10_gram599_left_eq box27686_10_gram599_right_eq box27686_10_gram600_checked box27686_10_gram603_checked

def box27686_10_gram595 : Tree 12 := .split 4 0x8073437187317031 1 10 (89047139133544) box27686_10_gram596 box27686_10_gram599
private theorem box27686_10_gram595_checked : box27686_10_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram593_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram595_run box27686_10_gram595_left_eq box27686_10_gram595_right_eq box27686_10_gram596_checked box27686_10_gram599_checked

def box27686_10_gram593 : Tree 12 := .split 0 0x0 1 7 (-89047139133546) box27686_10_gram594 box27686_10_gram595
private theorem box27686_10_gram593_checked : box27686_10_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram577_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram593_run box27686_10_gram593_left_eq box27686_10_gram593_right_eq box27686_10_gram594_checked box27686_10_gram595_checked

def box27686_10_gram577 : Tree 12 := .split 0 0x0 3 7 (85603011320107) box27686_10_gram578 box27686_10_gram593
private theorem box27686_10_gram577_checked : box27686_10_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram559_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram577_run box27686_10_gram577_left_eq box27686_10_gram577_right_eq box27686_10_gram578_checked box27686_10_gram593_checked

def box27686_10_gram559 : Tree 12 := .split 0 0x0 1 10 (65692610834925) box27686_10_gram560 box27686_10_gram577
theorem box27686_10_gram559_checked : box27686_10_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram558_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram559_run box27686_10_gram559_left_eq box27686_10_gram559_right_eq box27686_10_gram560_checked box27686_10_gram577_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
