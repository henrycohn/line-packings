module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram567_right.bind (run row27686Orientation.signs 2 0x84934371))).map Grid.toRows)
private def box27686_9_gram587_run0 : Option (Grid 12) := box27686_9_gram587_run0Rows.map Grid.ofRows
private theorem box27686_9_gram587_run0_eq : (box27686_9_gram567_right.bind (run row27686Orientation.signs 2 0x84934371)) = box27686_9_gram587_run0 := by decide +kernel

private theorem box27686_9_gram587_run : box27686_9_gram567_right.bind (run row27686Orientation.signs 2 0x84934371) = box27686_9_gram587_run0 :=
  box27686_9_gram587_run0_eq

private def box27686_9_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram587_run0 0 0 1 7 (-41842886894571) false).map Grid.toRows)
private def box27686_9_gram587_left : Option (Grid 12) := box27686_9_gram587_leftRows.map Grid.ofRows
private theorem box27686_9_gram587_left_eq : splitChild? row27686Orientation.signs box27686_9_gram587_run0 0 0 1 7 (-41842886894571) false = box27686_9_gram587_left := by decide +kernel

private def box27686_9_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram587_run0 0 0 1 7 (-41842886894571) true).map Grid.toRows)
private def box27686_9_gram587_right : Option (Grid 12) := box27686_9_gram587_rightRows.map Grid.ofRows
private theorem box27686_9_gram587_right_eq : splitChild? row27686Orientation.signs box27686_9_gram587_run0 0 0 1 7 (-41842886894571) true = box27686_9_gram587_right := by decide +kernel

private def box27686_9_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram587_left.bind (run row27686Orientation.signs 10 0x8174817387418490984084a7807387a1a4717031))).map Grid.toRows)
private def box27686_9_gram588_run0 : Option (Grid 12) := box27686_9_gram588_run0Rows.map Grid.ofRows
private theorem box27686_9_gram588_run0_eq : (box27686_9_gram587_left.bind (run row27686Orientation.signs 10 0x8174817387418490984084a7807387a1a4717031)) = box27686_9_gram588_run0 := by decide +kernel

private theorem box27686_9_gram588_run : box27686_9_gram587_left.bind (run row27686Orientation.signs 10 0x8174817387418490984084a7807387a1a4717031) = box27686_9_gram588_run0 :=
  box27686_9_gram588_run0_eq

def box27686_9_gram588 : Tree 12 := .close 10 0x8174817387418490984084a7807387a1a4717031
private theorem box27686_9_gram588_checked : box27686_9_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram587_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram588_run (by decide +kernel)

private theorem box27686_9_gram589_run : box27686_9_gram587_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram587_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram587_right

private def box27686_9_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram587_right 0 0 1 10 (41842886894570) false).map Grid.toRows)
private def box27686_9_gram589_left : Option (Grid 12) := box27686_9_gram589_leftRows.map Grid.ofRows
private theorem box27686_9_gram589_left_eq : splitChild? row27686Orientation.signs box27686_9_gram587_right 0 0 1 10 (41842886894570) false = box27686_9_gram589_left := by decide +kernel

private def box27686_9_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram587_right 0 0 1 10 (41842886894570) true).map Grid.toRows)
private def box27686_9_gram589_right : Option (Grid 12) := box27686_9_gram589_rightRows.map Grid.ofRows
private theorem box27686_9_gram589_right_eq : splitChild? row27686Orientation.signs box27686_9_gram587_right 0 0 1 10 (41842886894570) true = box27686_9_gram589_right := by decide +kernel

private def box27686_9_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram589_left.bind (run row27686Orientation.signs 4 0x765187a175a1a471))).map Grid.toRows)
private def box27686_9_gram590_run0 : Option (Grid 12) := box27686_9_gram590_run0Rows.map Grid.ofRows
private theorem box27686_9_gram590_run0_eq : (box27686_9_gram589_left.bind (run row27686Orientation.signs 4 0x765187a175a1a471)) = box27686_9_gram590_run0 := by decide +kernel

private theorem box27686_9_gram590_run : box27686_9_gram589_left.bind (run row27686Orientation.signs 4 0x765187a175a1a471) = box27686_9_gram590_run0 :=
  box27686_9_gram590_run0_eq

private def box27686_9_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram590_run0 0 0 3 7 (97315743676151) false).map Grid.toRows)
private def box27686_9_gram590_left : Option (Grid 12) := box27686_9_gram590_leftRows.map Grid.ofRows
private theorem box27686_9_gram590_left_eq : splitChild? row27686Orientation.signs box27686_9_gram590_run0 0 0 3 7 (97315743676151) false = box27686_9_gram590_left := by decide +kernel

private def box27686_9_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram590_run0 0 0 3 7 (97315743676151) true).map Grid.toRows)
private def box27686_9_gram590_right : Option (Grid 12) := box27686_9_gram590_rightRows.map Grid.ofRows
private theorem box27686_9_gram590_right_eq : splitChild? row27686Orientation.signs box27686_9_gram590_run0 0 0 3 7 (97315743676151) true = box27686_9_gram590_right := by decide +kernel

private def box27686_9_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram590_left.bind (run row27686Orientation.signs 11 0x63724081847376536372849032709830817380737031))).map Grid.toRows)
private def box27686_9_gram591_run0 : Option (Grid 12) := box27686_9_gram591_run0Rows.map Grid.ofRows
private theorem box27686_9_gram591_run0_eq : (box27686_9_gram590_left.bind (run row27686Orientation.signs 11 0x63724081847376536372849032709830817380737031)) = box27686_9_gram591_run0 := by decide +kernel

private theorem box27686_9_gram591_run : box27686_9_gram590_left.bind (run row27686Orientation.signs 11 0x63724081847376536372849032709830817380737031) = box27686_9_gram591_run0 :=
  box27686_9_gram591_run0_eq

private def box27686_9_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram591_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram591_left : Option (Grid 12) := box27686_9_gram591_leftRows.map Grid.ofRows
private theorem box27686_9_gram591_left_eq : splitChild? row27686Orientation.signs box27686_9_gram591_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram591_left := by decide +kernel

private def box27686_9_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram591_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram591_right : Option (Grid 12) := box27686_9_gram591_rightRows.map Grid.ofRows
private theorem box27686_9_gram591_right_eq : splitChild? row27686Orientation.signs box27686_9_gram591_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram591_right := by decide +kernel

private def box27686_9_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram591_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_9_gram592_run0 : Option (Grid 12) := box27686_9_gram592_run0Rows.map Grid.ofRows
private theorem box27686_9_gram592_run0_eq : (box27686_9_gram591_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_9_gram592_run0 := by decide +kernel

private theorem box27686_9_gram592_run : box27686_9_gram591_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_9_gram592_run0 :=
  box27686_9_gram592_run0_eq

def box27686_9_gram592 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_9_gram592_checked : box27686_9_gram592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram591_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram592_run (by decide +kernel)

private def box27686_9_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram591_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b25387a1b3a8b5865286864064a5857382735273a6534081547153718541637032706320321021737653607275a184a1a4715471a371537175417031))).map Grid.toRows)
private def box27686_9_gram593_run0 : Option (Grid 12) := box27686_9_gram593_run0Rows.map Grid.ofRows
private theorem box27686_9_gram593_run0_eq : (box27686_9_gram591_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b25387a1b3a8b5865286864064a5857382735273a6534081547153718541637032706320321021737653607275a184a1a4715471a371537175417031)) = box27686_9_gram593_run0 := by decide +kernel

private def box27686_9_gram593_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram593_run0.bind (run row27686Orientation.signs 2 0x32103287))).map Grid.toRows)
private def box27686_9_gram593_run32 : Option (Grid 12) := box27686_9_gram593_run32Rows.map Grid.ofRows
private theorem box27686_9_gram593_run32_eq : (box27686_9_gram593_run0.bind (run row27686Orientation.signs 2 0x32103287)) = box27686_9_gram593_run32 := by decide +kernel

private theorem box27686_9_gram593_run : box27686_9_gram591_right.bind (run row27686Orientation.signs 34 0x32103287218782b6b25387a1b3a8b5865286864064a5857382735273a6534081547153718541637032706320321021737653607275a184a1a4715471a371537175417031) = box27686_9_gram593_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x32103287218782b6b25387a1b3a8b5865286864064a5857382735273a6534081547153718541637032706320321021737653607275a184a1a4715471a371537175417031 box27686_9_gram593_run0_eq (box27686_9_gram593_run32_eq)

def box27686_9_gram593 : Tree 12 := .close 34 0x32103287218782b6b25387a1b3a8b5865286864064a5857382735273a6534081547153718541637032706320321021737653607275a184a1a4715471a371537175417031
private theorem box27686_9_gram593_checked : box27686_9_gram593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram591_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram593_run (by decide +kernel)

def box27686_9_gram591 : Tree 12 := .split 11 0x63724081847376536372849032709830817380737031 1 7 (-30143445767528) box27686_9_gram592 box27686_9_gram593
private theorem box27686_9_gram591_checked : box27686_9_gram591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram590_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram591_run box27686_9_gram591_left_eq box27686_9_gram591_right_eq box27686_9_gram592_checked box27686_9_gram593_checked

private def box27686_9_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram590_right.bind (run row27686Orientation.signs 32 0x82b6b2818271b190b2508640213032103287218782b6b586528660846453b2535043b0626490864096b8638743876087b5865286b27664a5b183867382732173a65376324081645185418490439063706387618760876072763284a1637063b996b8b398b098765363703270864064a5a653765354a182a150a1b781a481a081708140819831903184906370918385735273817376536372607287a184a17081408198319031803184903270b193b1839183b08381737653637287a184a17081918032709830b3a8b78384738173a0738073a3717031))).map Grid.toRows)
private def box27686_9_gram594_run0 : Option (Grid 12) := box27686_9_gram594_run0Rows.map Grid.ofRows
private theorem box27686_9_gram594_run0_eq : (box27686_9_gram590_right.bind (run row27686Orientation.signs 32 0x82b6b2818271b190b2508640213032103287218782b6b586528660846453b2535043b0626490864096b8638743876087b5865286b27664a5b183867382732173a65376324081645185418490439063706387618760876072763284a1637063b996b8b398b098765363703270864064a5a653765354a182a150a1b781a481a081708140819831903184906370918385735273817376536372607287a184a17081408198319031803184903270b193b1839183b08381737653637287a184a17081918032709830b3a8b78384738173a0738073a3717031)) = box27686_9_gram594_run0 := by decide +kernel

private def box27686_9_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram594_run0.bind (run row27686Orientation.signs 32 0x82b6b2818271b190b2508640213032103287218782b6b586528660846453b2535043b0626490864096b8638743876087b5865286b27664a5b183867382732173a65376324081645185418490439063706387618760876072763284a1637063b996b8b398b098765363703270864064a5a653765354a182a150a1b781a481a08170814081983190318490637091838573527381737653))).map Grid.toRows)
private def box27686_9_gram594_run32 : Option (Grid 12) := box27686_9_gram594_run32Rows.map Grid.ofRows
private theorem box27686_9_gram594_run32_eq : (box27686_9_gram594_run0.bind (run row27686Orientation.signs 32 0x82b6b2818271b190b2508640213032103287218782b6b586528660846453b2535043b0626490864096b8638743876087b5865286b27664a5b183867382732173a65376324081645185418490439063706387618760876072763284a1637063b996b8b398b098765363703270864064a5a653765354a182a150a1b781a481a08170814081983190318490637091838573527381737653)) = box27686_9_gram594_run32 := by decide +kernel

private def box27686_9_gram594_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram594_run32.bind (run row27686Orientation.signs 32 0x82b6b2818271b190b2508640213032103287218782b6b586528660846453b2535043b0626490864096b8638743876087b5865286b27664a5b183867382732173a6537632408164518541849043906370638761876087))).map Grid.toRows)
private def box27686_9_gram594_run64 : Option (Grid 12) := box27686_9_gram594_run64Rows.map Grid.ofRows
private theorem box27686_9_gram594_run64_eq : (box27686_9_gram594_run32.bind (run row27686Orientation.signs 32 0x82b6b2818271b190b2508640213032103287218782b6b586528660846453b2535043b0626490864096b8638743876087b5865286b27664a5b183867382732173a6537632408164518541849043906370638761876087)) = box27686_9_gram594_run64 := by decide +kernel

private def box27686_9_gram594_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram594_run64.bind (run row27686Orientation.signs 11 0x82b6b2818271b190b2508640213032103287218782b6))).map Grid.toRows)
private def box27686_9_gram594_run96 : Option (Grid 12) := box27686_9_gram594_run96Rows.map Grid.ofRows
private theorem box27686_9_gram594_run96_eq : (box27686_9_gram594_run64.bind (run row27686Orientation.signs 11 0x82b6b2818271b190b2508640213032103287218782b6)) = box27686_9_gram594_run96 := by decide +kernel

private theorem box27686_9_gram594_run : box27686_9_gram590_right.bind (run row27686Orientation.signs 107 0x82b6b2818271b190b2508640213032103287218782b6b586528660846453b2535043b0626490864096b8638743876087b5865286b27664a5b183867382732173a65376324081645185418490439063706387618760876072763284a1637063b996b8b398b098765363703270864064a5a653765354a182a150a1b781a481a081708140819831903184906370918385735273817376536372607287a184a17081408198319031803184903270b193b1839183b08381737653637287a184a17081918032709830b3a8b78384738173a0738073a3717031) = box27686_9_gram594_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0x82b6b2818271b190b2508640213032103287218782b6b586528660846453b2535043b0626490864096b8638743876087b5865286b27664a5b183867382732173a65376324081645185418490439063706387618760876072763284a1637063b996b8b398b098765363703270864064a5a653765354a182a150a1b781a481a081708140819831903184906370918385735273817376536372607287a184a17081408198319031803184903270b193b1839183b08381737653637287a184a17081918032709830b3a8b78384738173a0738073a3717031 box27686_9_gram594_run0_eq (run_from_eq row27686Orientation.signs 32 43 0x82b6b2818271b190b2508640213032103287218782b6b586528660846453b2535043b0626490864096b8638743876087b5865286b27664a5b183867382732173a65376324081645185418490439063706387618760876072763284a1637063b996b8b398b098765363703270864064a5a653765354a182a150a1b781a481a08170814081983190318490637091838573527381737653 box27686_9_gram594_run32_eq (run_from_eq row27686Orientation.signs 32 11 0x82b6b2818271b190b2508640213032103287218782b6b586528660846453b2535043b0626490864096b8638743876087b5865286b27664a5b183867382732173a6537632408164518541849043906370638761876087 box27686_9_gram594_run64_eq (box27686_9_gram594_run96_eq)))

def box27686_9_gram594 : Tree 12 := .close 107 0x82b6b2818271b190b2508640213032103287218782b6b586528660846453b2535043b0626490864096b8638743876087b5865286b27664a5b183867382732173a65376324081645185418490439063706387618760876072763284a1637063b996b8b398b098765363703270864064a5a653765354a182a150a1b781a481a081708140819831903184906370918385735273817376536372607287a184a17081408198319031803184903270b193b1839183b08381737653637287a184a17081918032709830b3a8b78384738173a0738073a3717031
private theorem box27686_9_gram594_checked : box27686_9_gram594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram590_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram594_run (by decide +kernel)

def box27686_9_gram590 : Tree 12 := .split 4 0x765187a175a1a471 3 7 (97315743676151) box27686_9_gram591 box27686_9_gram594
private theorem box27686_9_gram590_checked : box27686_9_gram590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram589_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram590_run box27686_9_gram590_left_eq box27686_9_gram590_right_eq box27686_9_gram591_checked box27686_9_gram594_checked

private theorem box27686_9_gram595_run : box27686_9_gram589_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram589_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram589_right

private def box27686_9_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram589_right 0 0 3 7 (97315743676151) false).map Grid.toRows)
private def box27686_9_gram595_left : Option (Grid 12) := box27686_9_gram595_leftRows.map Grid.ofRows
private theorem box27686_9_gram595_left_eq : splitChild? row27686Orientation.signs box27686_9_gram589_right 0 0 3 7 (97315743676151) false = box27686_9_gram595_left := by decide +kernel

private def box27686_9_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram589_right 0 0 3 7 (97315743676151) true).map Grid.toRows)
private def box27686_9_gram595_right : Option (Grid 12) := box27686_9_gram595_rightRows.map Grid.ofRows
private theorem box27686_9_gram595_right_eq : splitChild? row27686Orientation.signs box27686_9_gram589_right 0 0 3 7 (97315743676151) true = box27686_9_gram595_right := by decide +kernel

private def box27686_9_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram595_left.bind (run row27686Orientation.signs 3 0x983080737031))).map Grid.toRows)
private def box27686_9_gram596_run0 : Option (Grid 12) := box27686_9_gram596_run0Rows.map Grid.ofRows
private theorem box27686_9_gram596_run0_eq : (box27686_9_gram595_left.bind (run row27686Orientation.signs 3 0x983080737031)) = box27686_9_gram596_run0 := by decide +kernel

private theorem box27686_9_gram596_run : box27686_9_gram595_left.bind (run row27686Orientation.signs 3 0x983080737031) = box27686_9_gram596_run0 :=
  box27686_9_gram596_run0_eq

private def box27686_9_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram596_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram596_left : Option (Grid 12) := box27686_9_gram596_leftRows.map Grid.ofRows
private theorem box27686_9_gram596_left_eq : splitChild? row27686Orientation.signs box27686_9_gram596_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram596_left := by decide +kernel

private def box27686_9_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram596_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram596_right : Option (Grid 12) := box27686_9_gram596_rightRows.map Grid.ofRows
private theorem box27686_9_gram596_right_eq : splitChild? row27686Orientation.signs box27686_9_gram596_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram596_right := by decide +kernel

private def box27686_9_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram596_left.bind (run row27686Orientation.signs 14 0x87a187919741917481939783918398719731918091749783817387a1))).map Grid.toRows)
private def box27686_9_gram597_run0 : Option (Grid 12) := box27686_9_gram597_run0Rows.map Grid.ofRows
private theorem box27686_9_gram597_run0_eq : (box27686_9_gram596_left.bind (run row27686Orientation.signs 14 0x87a187919741917481939783918398719731918091749783817387a1)) = box27686_9_gram597_run0 := by decide +kernel

private theorem box27686_9_gram597_run : box27686_9_gram596_left.bind (run row27686Orientation.signs 14 0x87a187919741917481939783918398719731918091749783817387a1) = box27686_9_gram597_run0 :=
  box27686_9_gram597_run0_eq

def box27686_9_gram597 : Tree 12 := .close 14 0x87a187919741917481939783918398719731918091749783817387a1
private theorem box27686_9_gram597_checked : box27686_9_gram597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram596_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram597_run (by decide +kernel)

private def box27686_9_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram596_right.bind (run row27686Orientation.signs 14 0x6072847381737653637287a18571537184904390327075a140717031))).map Grid.toRows)
private def box27686_9_gram598_run0 : Option (Grid 12) := box27686_9_gram598_run0Rows.map Grid.ofRows
private theorem box27686_9_gram598_run0_eq : (box27686_9_gram596_right.bind (run row27686Orientation.signs 14 0x6072847381737653637287a18571537184904390327075a140717031)) = box27686_9_gram598_run0 := by decide +kernel

private theorem box27686_9_gram598_run : box27686_9_gram596_right.bind (run row27686Orientation.signs 14 0x6072847381737653637287a18571537184904390327075a140717031) = box27686_9_gram598_run0 :=
  box27686_9_gram598_run0_eq

private def box27686_9_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram598_run0 0 0 1 10 (53542328021613) false).map Grid.toRows)
private def box27686_9_gram598_left : Option (Grid 12) := box27686_9_gram598_leftRows.map Grid.ofRows
private theorem box27686_9_gram598_left_eq : splitChild? row27686Orientation.signs box27686_9_gram598_run0 0 0 1 10 (53542328021613) false = box27686_9_gram598_left := by decide +kernel

private def box27686_9_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram598_run0 0 0 1 10 (53542328021613) true).map Grid.toRows)
private def box27686_9_gram598_right : Option (Grid 12) := box27686_9_gram598_rightRows.map Grid.ofRows
private theorem box27686_9_gram598_right_eq : splitChild? row27686Orientation.signs box27686_9_gram598_run0 0 0 1 10 (53542328021613) true = box27686_9_gram598_right := by decide +kernel

private def box27686_9_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram598_left.bind (run row27686Orientation.signs 32 0x86b996b898b6867396536352763295416370984096b863876087528660727632849063709840864063a864a5918385738273527381738073a65376536372607287a184a1408153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_9_gram599_run0 : Option (Grid 12) := box27686_9_gram599_run0Rows.map Grid.ofRows
private theorem box27686_9_gram599_run0_eq : (box27686_9_gram598_left.bind (run row27686Orientation.signs 32 0x86b996b898b6867396536352763295416370984096b863876087528660727632849063709840864063a864a5918385738273527381738073a65376536372607287a184a1408153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320)) = box27686_9_gram599_run0 := by decide +kernel

private def box27686_9_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram599_run0.bind (run row27686Orientation.signs 25 0x86b996b898b6867396536352763295416370984096b863876087528660727632849063709840864063a864a5918385738273))).map Grid.toRows)
private def box27686_9_gram599_run32 : Option (Grid 12) := box27686_9_gram599_run32Rows.map Grid.ofRows
private theorem box27686_9_gram599_run32_eq : (box27686_9_gram599_run0.bind (run row27686Orientation.signs 25 0x86b996b898b6867396536352763295416370984096b863876087528660727632849063709840864063a864a5918385738273)) = box27686_9_gram599_run32 := by decide +kernel

private theorem box27686_9_gram599_run : box27686_9_gram598_left.bind (run row27686Orientation.signs 57 0x86b996b898b6867396536352763295416370984096b863876087528660727632849063709840864063a864a5918385738273527381738073a65376536372607287a184a1408153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320) = box27686_9_gram599_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x86b996b898b6867396536352763295416370984096b863876087528660727632849063709840864063a864a5918385738273527381738073a65376536372607287a184a1408153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320 box27686_9_gram599_run0_eq (box27686_9_gram599_run32_eq)

def box27686_9_gram599 : Tree 12 := .close 57 0x86b996b898b6867396536352763295416370984096b863876087528660727632849063709840864063a864a5918385738273527381738073a65376536372607287a184a1408153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320
private theorem box27686_9_gram599_checked : box27686_9_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram598_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram599_run (by decide +kernel)

private def box27686_9_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram598_right.bind (run row27686Orientation.signs 28 0x64a5a65360727653632060727653632060727653645191809840632061a5a68585735273408154715371807387a185a175a184a1a471a371))).map Grid.toRows)
private def box27686_9_gram600_run0 : Option (Grid 12) := box27686_9_gram600_run0Rows.map Grid.ofRows
private theorem box27686_9_gram600_run0_eq : (box27686_9_gram598_right.bind (run row27686Orientation.signs 28 0x64a5a65360727653632060727653632060727653645191809840632061a5a68585735273408154715371807387a185a175a184a1a471a371)) = box27686_9_gram600_run0 := by decide +kernel

private theorem box27686_9_gram600_run : box27686_9_gram598_right.bind (run row27686Orientation.signs 28 0x64a5a65360727653632060727653632060727653645191809840632061a5a68585735273408154715371807387a185a175a184a1a471a371) = box27686_9_gram600_run0 :=
  box27686_9_gram600_run0_eq

private def box27686_9_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram600_run0 0 0 3 7 (91298003731872) false).map Grid.toRows)
private def box27686_9_gram600_left : Option (Grid 12) := box27686_9_gram600_leftRows.map Grid.ofRows
private theorem box27686_9_gram600_left_eq : splitChild? row27686Orientation.signs box27686_9_gram600_run0 0 0 3 7 (91298003731872) false = box27686_9_gram600_left := by decide +kernel

private def box27686_9_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram600_run0 0 0 3 7 (91298003731872) true).map Grid.toRows)
private def box27686_9_gram600_right : Option (Grid 12) := box27686_9_gram600_rightRows.map Grid.ofRows
private theorem box27686_9_gram600_right_eq : splitChild? row27686Orientation.signs box27686_9_gram600_run0 0 0 3 7 (91298003731872) true = box27686_9_gram600_right := by decide +kernel

private def box27686_9_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram600_left.bind (run row27686Orientation.signs 20 0x5286857686758273763287a185a1327063a8a685857352738173a6536352a3715371703132708640))).map Grid.toRows)
private def box27686_9_gram601_run0 : Option (Grid 12) := box27686_9_gram601_run0Rows.map Grid.ofRows
private theorem box27686_9_gram601_run0_eq : (box27686_9_gram600_left.bind (run row27686Orientation.signs 20 0x5286857686758273763287a185a1327063a8a685857352738173a6536352a3715371703132708640)) = box27686_9_gram601_run0 := by decide +kernel

private theorem box27686_9_gram601_run : box27686_9_gram600_left.bind (run row27686Orientation.signs 20 0x5286857686758273763287a185a1327063a8a685857352738173a6536352a3715371703132708640) = box27686_9_gram601_run0 :=
  box27686_9_gram601_run0_eq

def box27686_9_gram601 : Tree 12 := .close 20 0x5286857686758273763287a185a1327063a8a685857352738173a6536352a3715371703132708640
private theorem box27686_9_gram601_checked : box27686_9_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram600_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram601_run (by decide +kernel)

private def box27686_9_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram600_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b696758675635276329541327096b863a8a68597839183857352738173a6536352a37153717031327086406320))).map Grid.toRows)
private def box27686_9_gram602_run0 : Option (Grid 12) := box27686_9_gram602_run0Rows.map Grid.ofRows
private theorem box27686_9_gram602_run0_eq : (box27686_9_gram600_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b696758675635276329541327096b863a8a68597839183857352738173a6536352a37153717031327086406320)) = box27686_9_gram602_run0 := by decide +kernel

private theorem box27686_9_gram602_run : box27686_9_gram600_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b696758675635276329541327096b863a8a68597839183857352738173a6536352a37153717031327086406320) = box27686_9_gram602_run0 :=
  box27686_9_gram602_run0_eq

def box27686_9_gram602 : Tree 12 := .close 26 0x63b996b8b39898b696758675635276329541327096b863a8a68597839183857352738173a6536352a37153717031327086406320
private theorem box27686_9_gram602_checked : box27686_9_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram600_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram602_run (by decide +kernel)

def box27686_9_gram600 : Tree 12 := .split 28 0x64a5a65360727653632060727653632060727653645191809840632061a5a68585735273408154715371807387a185a175a184a1a471a371 3 7 (91298003731872) box27686_9_gram601 box27686_9_gram602
private theorem box27686_9_gram600_checked : box27686_9_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram598_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram600_run box27686_9_gram600_left_eq box27686_9_gram600_right_eq box27686_9_gram601_checked box27686_9_gram602_checked

def box27686_9_gram598 : Tree 12 := .split 14 0x6072847381737653637287a18571537184904390327075a140717031 1 10 (53542328021613) box27686_9_gram599 box27686_9_gram600
private theorem box27686_9_gram598_checked : box27686_9_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram596_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram598_run box27686_9_gram598_left_eq box27686_9_gram598_right_eq box27686_9_gram599_checked box27686_9_gram600_checked

def box27686_9_gram596 : Tree 12 := .split 3 0x983080737031 1 7 (-30143445767528) box27686_9_gram597 box27686_9_gram598
private theorem box27686_9_gram596_checked : box27686_9_gram596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram595_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram596_run box27686_9_gram596_left_eq box27686_9_gram596_right_eq box27686_9_gram597_checked box27686_9_gram598_checked

private def box27686_9_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram595_right.bind (run row27686Orientation.signs 10 0x918384738173807387a191809830817380737031))).map Grid.toRows)
private def box27686_9_gram603_run0 : Option (Grid 12) := box27686_9_gram603_run0Rows.map Grid.ofRows
private theorem box27686_9_gram603_run0_eq : (box27686_9_gram595_right.bind (run row27686Orientation.signs 10 0x918384738173807387a191809830817380737031)) = box27686_9_gram603_run0 := by decide +kernel

private theorem box27686_9_gram603_run : box27686_9_gram595_right.bind (run row27686Orientation.signs 10 0x918384738173807387a191809830817380737031) = box27686_9_gram603_run0 :=
  box27686_9_gram603_run0_eq

private def box27686_9_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram603_run0 0 0 1 7 (-30143445767528) false).map Grid.toRows)
private def box27686_9_gram603_left : Option (Grid 12) := box27686_9_gram603_leftRows.map Grid.ofRows
private theorem box27686_9_gram603_left_eq : splitChild? row27686Orientation.signs box27686_9_gram603_run0 0 0 1 7 (-30143445767528) false = box27686_9_gram603_left := by decide +kernel

private def box27686_9_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram603_run0 0 0 1 7 (-30143445767528) true).map Grid.toRows)
private def box27686_9_gram603_right : Option (Grid 12) := box27686_9_gram603_rightRows.map Grid.ofRows
private theorem box27686_9_gram603_right_eq : splitChild? row27686Orientation.signs box27686_9_gram603_run0 0 0 1 7 (-30143445767528) true = box27686_9_gram603_right := by decide +kernel

private def box27686_9_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram603_left.bind (run row27686Orientation.signs 14 0x87a1879197419174817497839183817387a184a19871a47197418490))).map Grid.toRows)
private def box27686_9_gram604_run0 : Option (Grid 12) := box27686_9_gram604_run0Rows.map Grid.ofRows
private theorem box27686_9_gram604_run0_eq : (box27686_9_gram603_left.bind (run row27686Orientation.signs 14 0x87a1879197419174817497839183817387a184a19871a47197418490)) = box27686_9_gram604_run0 := by decide +kernel

private theorem box27686_9_gram604_run : box27686_9_gram603_left.bind (run row27686Orientation.signs 14 0x87a1879197419174817497839183817387a184a19871a47197418490) = box27686_9_gram604_run0 :=
  box27686_9_gram604_run0_eq

def box27686_9_gram604 : Tree 12 := .close 14 0x87a1879197419174817497839183817387a184a19871a47197418490
private theorem box27686_9_gram604_checked : box27686_9_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram603_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram604_run (by decide +kernel)

private def box27686_9_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram603_right.bind (run row27686Orientation.signs 28 0x7653607263207653607263207653607263207653607263207653607263207653857153718490327063208073607275a14081437170318490))).map Grid.toRows)
private def box27686_9_gram605_run0 : Option (Grid 12) := box27686_9_gram605_run0Rows.map Grid.ofRows
private theorem box27686_9_gram605_run0_eq : (box27686_9_gram603_right.bind (run row27686Orientation.signs 28 0x7653607263207653607263207653607263207653607263207653607263207653857153718490327063208073607275a14081437170318490)) = box27686_9_gram605_run0 := by decide +kernel

private theorem box27686_9_gram605_run : box27686_9_gram603_right.bind (run row27686Orientation.signs 28 0x7653607263207653607263207653607263207653607263207653607263207653857153718490327063208073607275a14081437170318490) = box27686_9_gram605_run0 :=
  box27686_9_gram605_run0_eq

private def box27686_9_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram605_run0 0 0 1 10 (53542328021613) false).map Grid.toRows)
private def box27686_9_gram605_left : Option (Grid 12) := box27686_9_gram605_leftRows.map Grid.ofRows
private theorem box27686_9_gram605_left_eq : splitChild? row27686Orientation.signs box27686_9_gram605_run0 0 0 1 10 (53542328021613) false = box27686_9_gram605_left := by decide +kernel

private def box27686_9_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram605_run0 0 0 1 10 (53542328021613) true).map Grid.toRows)
private def box27686_9_gram605_right : Option (Grid 12) := box27686_9_gram605_rightRows.map Grid.ofRows
private theorem box27686_9_gram605_right_eq : splitChild? row27686Orientation.signs box27686_9_gram605_run0 0 0 1 10 (53542328021613) true = box27686_9_gram605_right := by decide +kernel

private def box27686_9_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram605_left.bind (run row27686Orientation.signs 32 0x409898b6965363709840864096b86387608764a580736072763287a184a170814081645195419031a6908490637032709840864060a996b863a864a561a5a685a97497839183857381738073a6537653607287a185a184a1a08170814081547153716451983197319031849063709840864064a561a5a685a983918385738173a0738073a6537653607287a185a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_9_gram606_run0 : Option (Grid 12) := box27686_9_gram606_run0Rows.map Grid.ofRows
private theorem box27686_9_gram606_run0_eq : (box27686_9_gram605_left.bind (run row27686Orientation.signs 32 0x409898b6965363709840864096b86387608764a580736072763287a184a170814081645195419031a6908490637032709840864060a996b863a864a561a5a685a97497839183857381738073a6537653607287a185a184a1a08170814081547153716451983197319031849063709840864064a561a5a685a983918385738173a0738073a6537653607287a185a175a184a154a1a471a3716320)) = box27686_9_gram606_run0 := by decide +kernel

private def box27686_9_gram606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram606_run0.bind (run row27686Orientation.signs 32 0x409898b6965363709840864096b86387608764a580736072763287a184a170814081645195419031a6908490637032709840864060a996b863a864a561a5a685a97497839183857381738073a6537653607287a185a184a1a081))).map Grid.toRows)
private def box27686_9_gram606_run32 : Option (Grid 12) := box27686_9_gram606_run32Rows.map Grid.ofRows
private theorem box27686_9_gram606_run32_eq : (box27686_9_gram606_run0.bind (run row27686Orientation.signs 32 0x409898b6965363709840864096b86387608764a580736072763287a184a170814081645195419031a6908490637032709840864060a996b863a864a561a5a685a97497839183857381738073a6537653607287a185a184a1a081)) = box27686_9_gram606_run32 := by decide +kernel

private def box27686_9_gram606_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram606_run32.bind (run row27686Orientation.signs 13 0x409898b6965363709840864096b86387608764a5807360727632))).map Grid.toRows)
private def box27686_9_gram606_run64 : Option (Grid 12) := box27686_9_gram606_run64Rows.map Grid.ofRows
private theorem box27686_9_gram606_run64_eq : (box27686_9_gram606_run32.bind (run row27686Orientation.signs 13 0x409898b6965363709840864096b86387608764a5807360727632)) = box27686_9_gram606_run64 := by decide +kernel

private theorem box27686_9_gram606_run : box27686_9_gram605_left.bind (run row27686Orientation.signs 77 0x409898b6965363709840864096b86387608764a580736072763287a184a170814081645195419031a6908490637032709840864060a996b863a864a561a5a685a97497839183857381738073a6537653607287a185a184a1a08170814081547153716451983197319031849063709840864064a561a5a685a983918385738173a0738073a6537653607287a185a175a184a154a1a471a3716320) = box27686_9_gram606_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x409898b6965363709840864096b86387608764a580736072763287a184a170814081645195419031a6908490637032709840864060a996b863a864a561a5a685a97497839183857381738073a6537653607287a185a184a1a08170814081547153716451983197319031849063709840864064a561a5a685a983918385738173a0738073a6537653607287a185a175a184a154a1a471a3716320 box27686_9_gram606_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x409898b6965363709840864096b86387608764a580736072763287a184a170814081645195419031a6908490637032709840864060a996b863a864a561a5a685a97497839183857381738073a6537653607287a185a184a1a081 box27686_9_gram606_run32_eq (box27686_9_gram606_run64_eq))

def box27686_9_gram606 : Tree 12 := .close 77 0x409898b6965363709840864096b86387608764a580736072763287a184a170814081645195419031a6908490637032709840864060a996b863a864a561a5a685a97497839183857381738073a6537653607287a185a184a1a08170814081547153716451983197319031849063709840864064a561a5a685a983918385738173a0738073a6537653607287a185a175a184a154a1a471a3716320
private theorem box27686_9_gram606_checked : box27686_9_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram605_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram606_run (by decide +kernel)

private def box27686_9_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram605_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967576328671637096b8638760878675617560727632637063a861a56084765364536072a690637096b863a86084a9749783765364536072a69063709840864096b86084a974978376536453607287a18490439098408640634063a864a5a6857653607285a184a1a0814081645195419031a69096b861a5a685a97497839183857398408640632064a581738073a6537653607287a184a1a08140815471537164519031849061a5a685a983918385738173a0738073765387a185a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_9_gram607_run0 : Option (Grid 12) := box27686_9_gram607_run0Rows.map Grid.ofRows
private theorem box27686_9_gram607_run0_eq : (box27686_9_gram605_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967576328671637096b8638760878675617560727632637063a861a56084765364536072a690637096b863a86084a9749783765364536072a69063709840864096b86084a974978376536453607287a18490439098408640634063a864a5a6857653607285a184a1a0814081645195419031a69096b861a5a685a97497839183857398408640632064a581738073a6537653607287a184a1a08140815471537164519031849061a5a685a983918385738173a0738073765387a185a175a184a154a1a471a371)) = box27686_9_gram607_run0 := by decide +kernel

private def box27686_9_gram607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram607_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967576328671637096b8638760878675617560727632637063a861a56084765364536072a690637096b863a86084a9749783765364536072a69063709840864096b86084a974978376536453607287a18490439098408640634063a864a5a6857653607285a184a1a0814081645195419031a69096b861a5a685a97497839183857398408640))).map Grid.toRows)
private def box27686_9_gram607_run32 : Option (Grid 12) := box27686_9_gram607_run32Rows.map Grid.ofRows
private theorem box27686_9_gram607_run32_eq : (box27686_9_gram607_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967576328671637096b8638760878675617560727632637063a861a56084765364536072a690637096b863a86084a9749783765364536072a69063709840864096b86084a974978376536453607287a18490439098408640634063a864a5a6857653607285a184a1a0814081645195419031a69096b861a5a685a97497839183857398408640)) = box27686_9_gram607_run32 := by decide +kernel

private def box27686_9_gram607_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram607_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967576328671637096b8638760878675617560727632637063a861a56084765364536072a690637096b863a86084a9749783765364536072a69063709840864096b86084a974))).map Grid.toRows)
private def box27686_9_gram607_run64 : Option (Grid 12) := box27686_9_gram607_run64Rows.map Grid.ofRows
private theorem box27686_9_gram607_run64_eq : (box27686_9_gram607_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967576328671637096b8638760878675617560727632637063a861a56084765364536072a690637096b863a86084a9749783765364536072a69063709840864096b86084a974)) = box27686_9_gram607_run64 := by decide +kernel

private def box27686_9_gram607_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram607_run64.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967576328671))).map Grid.toRows)
private def box27686_9_gram607_run96 : Option (Grid 12) := box27686_9_gram607_run96Rows.map Grid.ofRows
private theorem box27686_9_gram607_run96_eq : (box27686_9_gram607_run64.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967576328671)) = box27686_9_gram607_run96 := by decide +kernel

private theorem box27686_9_gram607_run : box27686_9_gram605_right.bind (run row27686Orientation.signs 103 0x63b996b8b39898b6967576328671637096b8638760878675617560727632637063a861a56084765364536072a690637096b863a86084a9749783765364536072a69063709840864096b86084a974978376536453607287a18490439098408640634063a864a5a6857653607285a184a1a0814081645195419031a69096b861a5a685a97497839183857398408640632064a581738073a6537653607287a184a1a08140815471537164519031849061a5a685a983918385738173a0738073765387a185a175a184a154a1a471a371) = box27686_9_gram607_run96 :=
  run_from_eq row27686Orientation.signs 32 71 0x63b996b8b39898b6967576328671637096b8638760878675617560727632637063a861a56084765364536072a690637096b863a86084a9749783765364536072a69063709840864096b86084a974978376536453607287a18490439098408640634063a864a5a6857653607285a184a1a0814081645195419031a69096b861a5a685a97497839183857398408640632064a581738073a6537653607287a184a1a08140815471537164519031849061a5a685a983918385738173a0738073765387a185a175a184a154a1a471a371 box27686_9_gram607_run0_eq (run_from_eq row27686Orientation.signs 32 39 0x63b996b8b39898b6967576328671637096b8638760878675617560727632637063a861a56084765364536072a690637096b863a86084a9749783765364536072a69063709840864096b86084a974978376536453607287a18490439098408640634063a864a5a6857653607285a184a1a0814081645195419031a69096b861a5a685a97497839183857398408640 box27686_9_gram607_run32_eq (run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b6967576328671637096b8638760878675617560727632637063a861a56084765364536072a690637096b863a86084a9749783765364536072a69063709840864096b86084a974 box27686_9_gram607_run64_eq (box27686_9_gram607_run96_eq)))

def box27686_9_gram607 : Tree 12 := .close 103 0x63b996b8b39898b6967576328671637096b8638760878675617560727632637063a861a56084765364536072a690637096b863a86084a9749783765364536072a69063709840864096b86084a974978376536453607287a18490439098408640634063a864a5a6857653607285a184a1a0814081645195419031a69096b861a5a685a97497839183857398408640632064a581738073a6537653607287a184a1a08140815471537164519031849061a5a685a983918385738173a0738073765387a185a175a184a154a1a471a371
private theorem box27686_9_gram607_checked : box27686_9_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram605_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram607_run (by decide +kernel)

def box27686_9_gram605 : Tree 12 := .split 28 0x7653607263207653607263207653607263207653607263207653607263207653857153718490327063208073607275a14081437170318490 1 10 (53542328021613) box27686_9_gram606 box27686_9_gram607
private theorem box27686_9_gram605_checked : box27686_9_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram603_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram605_run box27686_9_gram605_left_eq box27686_9_gram605_right_eq box27686_9_gram606_checked box27686_9_gram607_checked

def box27686_9_gram603 : Tree 12 := .split 10 0x918384738173807387a191809830817380737031 1 7 (-30143445767528) box27686_9_gram604 box27686_9_gram605
private theorem box27686_9_gram603_checked : box27686_9_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram595_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram603_run box27686_9_gram603_left_eq box27686_9_gram603_right_eq box27686_9_gram604_checked box27686_9_gram605_checked

def box27686_9_gram595 : Tree 12 := .split 0 0x0 3 7 (97315743676151) box27686_9_gram596 box27686_9_gram603
private theorem box27686_9_gram595_checked : box27686_9_gram595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram589_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram595_run box27686_9_gram595_left_eq box27686_9_gram595_right_eq box27686_9_gram596_checked box27686_9_gram603_checked

def box27686_9_gram589 : Tree 12 := .split 0 0x0 1 10 (41842886894570) box27686_9_gram590 box27686_9_gram595
private theorem box27686_9_gram589_checked : box27686_9_gram589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram587_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram589_run box27686_9_gram589_left_eq box27686_9_gram589_right_eq box27686_9_gram590_checked box27686_9_gram595_checked

def box27686_9_gram587 : Tree 12 := .split 2 0x84934371 1 7 (-41842886894571) box27686_9_gram588 box27686_9_gram589
theorem box27686_9_gram587_checked : box27686_9_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram567_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram587_run box27686_9_gram587_left_eq box27686_9_gram587_right_eq box27686_9_gram588_checked box27686_9_gram589_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
