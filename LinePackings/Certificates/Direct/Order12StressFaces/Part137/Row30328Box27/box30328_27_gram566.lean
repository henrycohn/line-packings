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
private def box30328_27_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram540_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_27_gram566_run0 : Option (Grid 12) := box30328_27_gram566_run0Rows.map Grid.ofRows
private theorem box30328_27_gram566_run0_eq : (box30328_27_gram540_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_27_gram566_run0 := by decide +kernel

private theorem box30328_27_gram566_run : box30328_27_gram540_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_27_gram566_run0 :=
  box30328_27_gram566_run0_eq

private def box30328_27_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram566_run0 0 0 5 7 (-148230337958779) false).map Grid.toRows)
private def box30328_27_gram566_left : Option (Grid 12) := box30328_27_gram566_leftRows.map Grid.ofRows
private theorem box30328_27_gram566_left_eq : splitChild? row30328Orientation.signs box30328_27_gram566_run0 0 0 5 7 (-148230337958779) false = box30328_27_gram566_left := by decide +kernel

private def box30328_27_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram566_run0 0 0 5 7 (-148230337958779) true).map Grid.toRows)
private def box30328_27_gram566_right : Option (Grid 12) := box30328_27_gram566_rightRows.map Grid.ofRows
private theorem box30328_27_gram566_right_eq : splitChild? row30328Orientation.signs box30328_27_gram566_run0 0 0 5 7 (-148230337958779) true = box30328_27_gram566_right := by decide +kernel

private def box30328_27_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram566_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram567_run0 : Option (Grid 12) := box30328_27_gram567_run0Rows.map Grid.ofRows
private theorem box30328_27_gram567_run0_eq : (box30328_27_gram566_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram567_run0 := by decide +kernel

private theorem box30328_27_gram567_run : box30328_27_gram566_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram567_run0 :=
  box30328_27_gram567_run0_eq

def box30328_27_gram567 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram567_checked : box30328_27_gram567.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram566_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram567_run (by decide +kernel)

private def box30328_27_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram566_right.bind (run row30328Orientation.signs 8 0x6372327072b5b2a0b0a5ba75b075a075))).map Grid.toRows)
private def box30328_27_gram568_run0 : Option (Grid 12) := box30328_27_gram568_run0Rows.map Grid.ofRows
private theorem box30328_27_gram568_run0_eq : (box30328_27_gram566_right.bind (run row30328Orientation.signs 8 0x6372327072b5b2a0b0a5ba75b075a075)) = box30328_27_gram568_run0 := by decide +kernel

private theorem box30328_27_gram568_run : box30328_27_gram566_right.bind (run row30328Orientation.signs 8 0x6372327072b5b2a0b0a5ba75b075a075) = box30328_27_gram568_run0 :=
  box30328_27_gram568_run0_eq

private def box30328_27_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram568_run0 0 0 0 5 (197664367016987) false).map Grid.toRows)
private def box30328_27_gram568_left : Option (Grid 12) := box30328_27_gram568_leftRows.map Grid.ofRows
private theorem box30328_27_gram568_left_eq : splitChild? row30328Orientation.signs box30328_27_gram568_run0 0 0 0 5 (197664367016987) false = box30328_27_gram568_left := by decide +kernel

private def box30328_27_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram568_run0 0 0 0 5 (197664367016987) true).map Grid.toRows)
private def box30328_27_gram568_right : Option (Grid 12) := box30328_27_gram568_rightRows.map Grid.ofRows
private theorem box30328_27_gram568_right_eq : splitChild? row30328Orientation.signs box30328_27_gram568_run0 0 0 0 5 (197664367016987) true = box30328_27_gram568_right := by decide +kernel

private def box30328_27_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram568_left.bind (run row30328Orientation.signs 12 0xa8b7a2b5a0b5b0a58073b05287b0b2a0a0b56072b0527250))).map Grid.toRows)
private def box30328_27_gram569_run0 : Option (Grid 12) := box30328_27_gram569_run0Rows.map Grid.ofRows
private theorem box30328_27_gram569_run0_eq : (box30328_27_gram568_left.bind (run row30328Orientation.signs 12 0xa8b7a2b5a0b5b0a58073b05287b0b2a0a0b56072b0527250)) = box30328_27_gram569_run0 := by decide +kernel

private theorem box30328_27_gram569_run : box30328_27_gram568_left.bind (run row30328Orientation.signs 12 0xa8b7a2b5a0b5b0a58073b05287b0b2a0a0b56072b0527250) = box30328_27_gram569_run0 :=
  box30328_27_gram569_run0_eq

private def box30328_27_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram569_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram569_left : Option (Grid 12) := box30328_27_gram569_leftRows.map Grid.ofRows
private theorem box30328_27_gram569_left_eq : splitChild? row30328Orientation.signs box30328_27_gram569_run0 0 0 0 7 (107299416468302) false = box30328_27_gram569_left := by decide +kernel

private def box30328_27_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram569_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram569_right : Option (Grid 12) := box30328_27_gram569_rightRows.map Grid.ofRows
private theorem box30328_27_gram569_right_eq : splitChild? row30328Orientation.signs box30328_27_gram569_run0 0 0 0 7 (107299416468302) true = box30328_27_gram569_right := by decide +kernel

private def box30328_27_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram569_left.bind (run row30328Orientation.signs 32 0x652065876087807387b087308073805287b082a082b686738073805287b0873063b882b6b376805282a08670637063b8b3a782b6a853607272a08670a3705370))).map Grid.toRows)
private def box30328_27_gram570_run0 : Option (Grid 12) := box30328_27_gram570_run0Rows.map Grid.ofRows
private theorem box30328_27_gram570_run0_eq : (box30328_27_gram569_left.bind (run row30328Orientation.signs 32 0x652065876087807387b087308073805287b082a082b686738073805287b0873063b882b6b376805282a08670637063b8b3a782b6a853607272a08670a3705370)) = box30328_27_gram570_run0 := by decide +kernel

private theorem box30328_27_gram570_run : box30328_27_gram569_left.bind (run row30328Orientation.signs 32 0x652065876087807387b087308073805287b082a082b686738073805287b0873063b882b6b376805282a08670637063b8b3a782b6a853607272a08670a3705370) = box30328_27_gram570_run0 :=
  box30328_27_gram570_run0_eq

def box30328_27_gram570 : Tree 12 := .close 32 0x652065876087807387b087308073805287b082a082b686738073805287b0873063b882b6b376805282a08670637063b8b3a782b6a853607272a08670a3705370
private theorem box30328_27_gram570_checked : box30328_27_gram570.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram569_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram570_run (by decide +kernel)

private def box30328_27_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram569_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram571_run0 : Option (Grid 12) := box30328_27_gram571_run0Rows.map Grid.ofRows
private theorem box30328_27_gram571_run0_eq : (box30328_27_gram569_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram571_run0 := by decide +kernel

private theorem box30328_27_gram571_run : box30328_27_gram569_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram571_run0 :=
  box30328_27_gram571_run0_eq

def box30328_27_gram571 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram571_checked : box30328_27_gram571.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram569_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram571_run (by decide +kernel)

def box30328_27_gram569 : Tree 12 := .split 12 0xa8b7a2b5a0b5b0a58073b05287b0b2a0a0b56072b0527250 0 7 (107299416468302) box30328_27_gram570 box30328_27_gram571
private theorem box30328_27_gram569_checked : box30328_27_gram569.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram568_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram569_run box30328_27_gram569_left_eq box30328_27_gram569_right_eq box30328_27_gram570_checked box30328_27_gram571_checked

private def box30328_27_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram568_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram572_run0 : Option (Grid 12) := box30328_27_gram572_run0Rows.map Grid.ofRows
private theorem box30328_27_gram572_run0_eq : (box30328_27_gram568_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram572_run0 := by decide +kernel

private theorem box30328_27_gram572_run : box30328_27_gram568_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram572_run0 :=
  box30328_27_gram572_run0_eq

def box30328_27_gram572 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram572_checked : box30328_27_gram572.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram568_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram572_run (by decide +kernel)

def box30328_27_gram568 : Tree 12 := .split 8 0x6372327072b5b2a0b0a5ba75b075a075 0 5 (197664367016987) box30328_27_gram569 box30328_27_gram572
private theorem box30328_27_gram568_checked : box30328_27_gram568.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram566_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram568_run box30328_27_gram568_left_eq box30328_27_gram568_right_eq box30328_27_gram569_checked box30328_27_gram572_checked

def box30328_27_gram566 : Tree 12 := .split 1 0xa073 5 7 (-148230337958779) box30328_27_gram567 box30328_27_gram568
theorem box30328_27_gram566_checked : box30328_27_gram566.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram540_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram566_run box30328_27_gram566_left_eq box30328_27_gram566_right_eq box30328_27_gram567_checked box30328_27_gram568_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
