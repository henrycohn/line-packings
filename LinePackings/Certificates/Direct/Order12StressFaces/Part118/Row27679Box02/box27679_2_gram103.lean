module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box02.Bounds

/-! # Gram checks for row 27679 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_2_gram103_run : box27679_2_gram69_right.bind (run row27679Orientation.signs 0 0x0) = box27679_2_gram69_right :=
  run_from_zero row27679Orientation.signs 0 box27679_2_gram69_right

private def box27679_2_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram69_right 0 0 1 7 (-80113272209722) false).map Grid.toRows)
private def box27679_2_gram103_left : Option (Grid 12) := box27679_2_gram103_leftRows.map Grid.ofRows
private theorem box27679_2_gram103_left_eq : splitChild? row27679Orientation.signs box27679_2_gram69_right 0 0 1 7 (-80113272209722) false = box27679_2_gram103_left := by decide +kernel

private def box27679_2_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram69_right 0 0 1 7 (-80113272209722) true).map Grid.toRows)
private def box27679_2_gram103_right : Option (Grid 12) := box27679_2_gram103_rightRows.map Grid.ofRows
private theorem box27679_2_gram103_right_eq : splitChild? row27679Orientation.signs box27679_2_gram69_right 0 0 1 7 (-80113272209722) true = box27679_2_gram103_right := by decide +kernel

private theorem box27679_2_gram104_run : box27679_2_gram103_left.bind (run row27679Orientation.signs 0 0x0) = box27679_2_gram103_left :=
  run_from_zero row27679Orientation.signs 0 box27679_2_gram103_left

private def box27679_2_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram103_left 0 0 3 4 (182646029337686) false).map Grid.toRows)
private def box27679_2_gram104_left : Option (Grid 12) := box27679_2_gram104_leftRows.map Grid.ofRows
private theorem box27679_2_gram104_left_eq : splitChild? row27679Orientation.signs box27679_2_gram103_left 0 0 3 4 (182646029337686) false = box27679_2_gram104_left := by decide +kernel

private def box27679_2_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram103_left 0 0 3 4 (182646029337686) true).map Grid.toRows)
private def box27679_2_gram104_right : Option (Grid 12) := box27679_2_gram104_rightRows.map Grid.ofRows
private theorem box27679_2_gram104_right_eq : splitChild? row27679Orientation.signs box27679_2_gram103_left 0 0 3 4 (182646029337686) true = box27679_2_gram104_right := by decide +kernel

private def box27679_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram104_left.bind (run row27679Orientation.signs 4 0x9140914390434031))).map Grid.toRows)
private def box27679_2_gram105_run0 : Option (Grid 12) := box27679_2_gram105_run0Rows.map Grid.ofRows
private theorem box27679_2_gram105_run0_eq : (box27679_2_gram104_left.bind (run row27679Orientation.signs 4 0x9140914390434031)) = box27679_2_gram105_run0 := by decide +kernel

private theorem box27679_2_gram105_run : box27679_2_gram104_left.bind (run row27679Orientation.signs 4 0x9140914390434031) = box27679_2_gram105_run0 :=
  box27679_2_gram105_run0_eq

private def box27679_2_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram105_run0 0 0 1 7 (-90839895924028) false).map Grid.toRows)
private def box27679_2_gram105_left : Option (Grid 12) := box27679_2_gram105_leftRows.map Grid.ofRows
private theorem box27679_2_gram105_left_eq : splitChild? row27679Orientation.signs box27679_2_gram105_run0 0 0 1 7 (-90839895924028) false = box27679_2_gram105_left := by decide +kernel

private def box27679_2_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram105_run0 0 0 1 7 (-90839895924028) true).map Grid.toRows)
private def box27679_2_gram105_right : Option (Grid 12) := box27679_2_gram105_rightRows.map Grid.ofRows
private theorem box27679_2_gram105_right_eq : splitChild? row27679Orientation.signs box27679_2_gram105_run0 0 0 1 7 (-90839895924028) true = box27679_2_gram105_right := by decide +kernel

private def box27679_2_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram105_left.bind (run row27679Orientation.signs 7 0xa397974070313270974173417041))).map Grid.toRows)
private def box27679_2_gram106_run0 : Option (Grid 12) := box27679_2_gram106_run0Rows.map Grid.ofRows
private theorem box27679_2_gram106_run0_eq : (box27679_2_gram105_left.bind (run row27679Orientation.signs 7 0xa397974070313270974173417041)) = box27679_2_gram106_run0 := by decide +kernel

private theorem box27679_2_gram106_run : box27679_2_gram105_left.bind (run row27679Orientation.signs 7 0xa397974070313270974173417041) = box27679_2_gram106_run0 :=
  box27679_2_gram106_run0_eq

private def box27679_2_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram106_run0 0 0 3 4 (173440687419519) false).map Grid.toRows)
private def box27679_2_gram106_left : Option (Grid 12) := box27679_2_gram106_leftRows.map Grid.ofRows
private theorem box27679_2_gram106_left_eq : splitChild? row27679Orientation.signs box27679_2_gram106_run0 0 0 3 4 (173440687419519) false = box27679_2_gram106_left := by decide +kernel

private def box27679_2_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram106_run0 0 0 3 4 (173440687419519) true).map Grid.toRows)
private def box27679_2_gram106_right : Option (Grid 12) := box27679_2_gram106_rightRows.map Grid.ofRows
private theorem box27679_2_gram106_right_eq : splitChild? row27679Orientation.signs box27679_2_gram106_run0 0 0 3 4 (173440687419519) true = box27679_2_gram106_right := by decide +kernel

private def box27679_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram106_left.bind (run row27679Orientation.signs 32 0xa781a871a84181a7a165a673a173a471a371a365a165a673a321a397a971a821a165a673a132a3976197217376329741327097409140a38791439043734170414031))).map Grid.toRows)
private def box27679_2_gram107_run0 : Option (Grid 12) := box27679_2_gram107_run0Rows.map Grid.ofRows
private theorem box27679_2_gram107_run0_eq : (box27679_2_gram106_left.bind (run row27679Orientation.signs 32 0xa781a871a84181a7a165a673a173a471a371a365a165a673a321a397a971a821a165a673a132a3976197217376329741327097409140a38791439043734170414031)) = box27679_2_gram107_run0 := by decide +kernel

private def box27679_2_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram107_run0.bind (run row27679Orientation.signs 1 0xa781))).map Grid.toRows)
private def box27679_2_gram107_run32 : Option (Grid 12) := box27679_2_gram107_run32Rows.map Grid.ofRows
private theorem box27679_2_gram107_run32_eq : (box27679_2_gram107_run0.bind (run row27679Orientation.signs 1 0xa781)) = box27679_2_gram107_run32 := by decide +kernel

private theorem box27679_2_gram107_run : box27679_2_gram106_left.bind (run row27679Orientation.signs 33 0xa781a871a84181a7a165a673a173a471a371a365a165a673a321a397a971a821a165a673a132a3976197217376329741327097409140a38791439043734170414031) = box27679_2_gram107_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0xa781a871a84181a7a165a673a173a471a371a365a165a673a321a397a971a821a165a673a132a3976197217376329741327097409140a38791439043734170414031 box27679_2_gram107_run0_eq (box27679_2_gram107_run32_eq)

def box27679_2_gram107 : Tree 12 := .close 33 0xa781a871a84181a7a165a673a173a471a371a365a165a673a321a397a971a821a165a673a132a3976197217376329741327097409140a38791439043734170414031
private theorem box27679_2_gram107_checked : box27679_2_gram107.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram106_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram107_run (by decide +kernel)

private def box27679_2_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram106_right.bind (run row27679Orientation.signs 24 0x719661a5a673a173a352a3213270a397a165a6736173217352637632a132974170313270a38721739143734170414031))).map Grid.toRows)
private def box27679_2_gram108_run0 : Option (Grid 12) := box27679_2_gram108_run0Rows.map Grid.ofRows
private theorem box27679_2_gram108_run0_eq : (box27679_2_gram106_right.bind (run row27679Orientation.signs 24 0x719661a5a673a173a352a3213270a397a165a6736173217352637632a132974170313270a38721739143734170414031)) = box27679_2_gram108_run0 := by decide +kernel

private theorem box27679_2_gram108_run : box27679_2_gram106_right.bind (run row27679Orientation.signs 24 0x719661a5a673a173a352a3213270a397a165a6736173217352637632a132974170313270a38721739143734170414031) = box27679_2_gram108_run0 :=
  box27679_2_gram108_run0_eq

def box27679_2_gram108 : Tree 12 := .close 24 0x719661a5a673a173a352a3213270a397a165a6736173217352637632a132974170313270a38721739143734170414031
private theorem box27679_2_gram108_checked : box27679_2_gram108.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram106_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram108_run (by decide +kernel)

def box27679_2_gram106 : Tree 12 := .split 7 0xa397974070313270974173417041 3 4 (173440687419519) box27679_2_gram107 box27679_2_gram108
private theorem box27679_2_gram106_checked : box27679_2_gram106.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram105_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram106_run box27679_2_gram106_left_eq box27679_2_gram106_right_eq box27679_2_gram107_checked box27679_2_gram108_checked

private def box27679_2_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram105_right.bind (run row27679Orientation.signs 2 0xa3979741))).map Grid.toRows)
private def box27679_2_gram109_run0 : Option (Grid 12) := box27679_2_gram109_run0Rows.map Grid.ofRows
private theorem box27679_2_gram109_run0_eq : (box27679_2_gram105_right.bind (run row27679Orientation.signs 2 0xa3979741)) = box27679_2_gram109_run0 := by decide +kernel

private theorem box27679_2_gram109_run : box27679_2_gram105_right.bind (run row27679Orientation.signs 2 0xa3979741) = box27679_2_gram109_run0 :=
  box27679_2_gram109_run0_eq

private def box27679_2_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram109_run0 0 0 3 4 (173440687419519) false).map Grid.toRows)
private def box27679_2_gram109_left : Option (Grid 12) := box27679_2_gram109_leftRows.map Grid.ofRows
private theorem box27679_2_gram109_left_eq : splitChild? row27679Orientation.signs box27679_2_gram109_run0 0 0 3 4 (173440687419519) false = box27679_2_gram109_left := by decide +kernel

private def box27679_2_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram109_run0 0 0 3 4 (173440687419519) true).map Grid.toRows)
private def box27679_2_gram109_right : Option (Grid 12) := box27679_2_gram109_rightRows.map Grid.ofRows
private theorem box27679_2_gram109_right_eq : splitChild? row27679Orientation.signs box27679_2_gram109_run0 0 0 3 4 (173440687419519) true = box27679_2_gram109_right := by decide +kernel

private def box27679_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram109_left.bind (run row27679Orientation.signs 27 0xa187a165a673a821a387a365a165a673a321a165a673a132a897a3976197217376329741983132709140a38791439043734170414031))).map Grid.toRows)
private def box27679_2_gram110_run0 : Option (Grid 12) := box27679_2_gram110_run0Rows.map Grid.ofRows
private theorem box27679_2_gram110_run0_eq : (box27679_2_gram109_left.bind (run row27679Orientation.signs 27 0xa187a165a673a821a387a365a165a673a321a165a673a132a897a3976197217376329741983132709140a38791439043734170414031)) = box27679_2_gram110_run0 := by decide +kernel

private theorem box27679_2_gram110_run : box27679_2_gram109_left.bind (run row27679Orientation.signs 27 0xa187a165a673a821a387a365a165a673a321a165a673a132a897a3976197217376329741983132709140a38791439043734170414031) = box27679_2_gram110_run0 :=
  box27679_2_gram110_run0_eq

def box27679_2_gram110 : Tree 12 := .close 27 0xa187a165a673a821a387a365a165a673a321a165a673a132a897a3976197217376329741983132709140a38791439043734170414031
private theorem box27679_2_gram110_checked : box27679_2_gram110.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram109_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram110_run (by decide +kernel)

private def box27679_2_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram109_right.bind (run row27679Orientation.signs 20 0x719661a5a673a173a352a321a397a165a673617321735263763297413270a3879143734170414031))).map Grid.toRows)
private def box27679_2_gram111_run0 : Option (Grid 12) := box27679_2_gram111_run0Rows.map Grid.ofRows
private theorem box27679_2_gram111_run0_eq : (box27679_2_gram109_right.bind (run row27679Orientation.signs 20 0x719661a5a673a173a352a321a397a165a673617321735263763297413270a3879143734170414031)) = box27679_2_gram111_run0 := by decide +kernel

private theorem box27679_2_gram111_run : box27679_2_gram109_right.bind (run row27679Orientation.signs 20 0x719661a5a673a173a352a321a397a165a673617321735263763297413270a3879143734170414031) = box27679_2_gram111_run0 :=
  box27679_2_gram111_run0_eq

def box27679_2_gram111 : Tree 12 := .close 20 0x719661a5a673a173a352a321a397a165a673617321735263763297413270a3879143734170414031
private theorem box27679_2_gram111_checked : box27679_2_gram111.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram109_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram111_run (by decide +kernel)

def box27679_2_gram109 : Tree 12 := .split 2 0xa3979741 3 4 (173440687419519) box27679_2_gram110 box27679_2_gram111
private theorem box27679_2_gram109_checked : box27679_2_gram109.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram105_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram109_run box27679_2_gram109_left_eq box27679_2_gram109_right_eq box27679_2_gram110_checked box27679_2_gram111_checked

def box27679_2_gram105 : Tree 12 := .split 4 0x9140914390434031 1 7 (-90839895924028) box27679_2_gram106 box27679_2_gram109
private theorem box27679_2_gram105_checked : box27679_2_gram105.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram104_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram105_run box27679_2_gram105_left_eq box27679_2_gram105_right_eq box27679_2_gram106_checked box27679_2_gram109_checked

private def box27679_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram104_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_2_gram112_run0 : Option (Grid 12) := box27679_2_gram112_run0Rows.map Grid.ofRows
private theorem box27679_2_gram112_run0_eq : (box27679_2_gram104_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_2_gram112_run0 := by decide +kernel

private theorem box27679_2_gram112_run : box27679_2_gram104_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_2_gram112_run0 :=
  box27679_2_gram112_run0_eq

def box27679_2_gram112 : Tree 12 := .close 1 0x7043
private theorem box27679_2_gram112_checked : box27679_2_gram112.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram104_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram112_run (by decide +kernel)

def box27679_2_gram104 : Tree 12 := .split 0 0x0 3 4 (182646029337686) box27679_2_gram105 box27679_2_gram112
private theorem box27679_2_gram104_checked : box27679_2_gram104.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram103_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram104_run box27679_2_gram104_left_eq box27679_2_gram104_right_eq box27679_2_gram105_checked box27679_2_gram112_checked

private def box27679_2_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram103_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_2_gram113_run0 : Option (Grid 12) := box27679_2_gram113_run0Rows.map Grid.ofRows
private theorem box27679_2_gram113_run0_eq : (box27679_2_gram103_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_2_gram113_run0 := by decide +kernel

private theorem box27679_2_gram113_run : box27679_2_gram103_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_2_gram113_run0 :=
  box27679_2_gram113_run0_eq

private def box27679_2_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram113_run0 0 0 3 4 (181917721669656) false).map Grid.toRows)
private def box27679_2_gram113_left : Option (Grid 12) := box27679_2_gram113_leftRows.map Grid.ofRows
private theorem box27679_2_gram113_left_eq : splitChild? row27679Orientation.signs box27679_2_gram113_run0 0 0 3 4 (181917721669656) false = box27679_2_gram113_left := by decide +kernel

private def box27679_2_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram113_run0 0 0 3 4 (181917721669656) true).map Grid.toRows)
private def box27679_2_gram113_right : Option (Grid 12) := box27679_2_gram113_rightRows.map Grid.ofRows
private theorem box27679_2_gram113_right_eq : splitChild? row27679Orientation.signs box27679_2_gram113_run0 0 0 3 4 (181917721669656) true = box27679_2_gram113_right := by decide +kernel

private def box27679_2_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram113_left.bind (run row27679Orientation.signs 5 0x32709140914390434031))).map Grid.toRows)
private def box27679_2_gram114_run0 : Option (Grid 12) := box27679_2_gram114_run0Rows.map Grid.ofRows
private theorem box27679_2_gram114_run0_eq : (box27679_2_gram113_left.bind (run row27679Orientation.signs 5 0x32709140914390434031)) = box27679_2_gram114_run0 := by decide +kernel

private theorem box27679_2_gram114_run : box27679_2_gram113_left.bind (run row27679Orientation.signs 5 0x32709140914390434031) = box27679_2_gram114_run0 :=
  box27679_2_gram114_run0_eq

private def box27679_2_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram114_run0 0 0 1 7 (-69386648495416) false).map Grid.toRows)
private def box27679_2_gram114_left : Option (Grid 12) := box27679_2_gram114_leftRows.map Grid.ofRows
private theorem box27679_2_gram114_left_eq : splitChild? row27679Orientation.signs box27679_2_gram114_run0 0 0 1 7 (-69386648495416) false = box27679_2_gram114_left := by decide +kernel

private def box27679_2_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram114_run0 0 0 1 7 (-69386648495416) true).map Grid.toRows)
private def box27679_2_gram114_right : Option (Grid 12) := box27679_2_gram114_rightRows.map Grid.ofRows
private theorem box27679_2_gram114_right_eq : splitChild? row27679Orientation.signs box27679_2_gram114_run0 0 0 1 7 (-69386648495416) true = box27679_2_gram114_right := by decide +kernel

private def box27679_2_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram114_left.bind (run row27679Orientation.signs 7 0x763232707031a397a38797417341))).map Grid.toRows)
private def box27679_2_gram115_run0 : Option (Grid 12) := box27679_2_gram115_run0Rows.map Grid.ofRows
private theorem box27679_2_gram115_run0_eq : (box27679_2_gram114_left.bind (run row27679Orientation.signs 7 0x763232707031a397a38797417341)) = box27679_2_gram115_run0 := by decide +kernel

private theorem box27679_2_gram115_run : box27679_2_gram114_left.bind (run row27679Orientation.signs 7 0x763232707031a397a38797417341) = box27679_2_gram115_run0 :=
  box27679_2_gram115_run0_eq

private def box27679_2_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram115_run0 0 0 3 4 (173076533585504) false).map Grid.toRows)
private def box27679_2_gram115_left : Option (Grid 12) := box27679_2_gram115_leftRows.map Grid.ofRows
private theorem box27679_2_gram115_left_eq : splitChild? row27679Orientation.signs box27679_2_gram115_run0 0 0 3 4 (173076533585504) false = box27679_2_gram115_left := by decide +kernel

private def box27679_2_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_2_gram115_run0 0 0 3 4 (173076533585504) true).map Grid.toRows)
private def box27679_2_gram115_right : Option (Grid 12) := box27679_2_gram115_rightRows.map Grid.ofRows
private theorem box27679_2_gram115_right_eq : splitChild? row27679Orientation.signs box27679_2_gram115_run0 0 0 3 4 (173076533585504) true = box27679_2_gram115_right := by decide +kernel

private def box27679_2_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram115_left.bind (run row27679Orientation.signs 26 0xa187a165a673a352a821a365a165a67353412130a397763254719741827032709140617375635263914390438043734170414031))).map Grid.toRows)
private def box27679_2_gram116_run0 : Option (Grid 12) := box27679_2_gram116_run0Rows.map Grid.ofRows
private theorem box27679_2_gram116_run0_eq : (box27679_2_gram115_left.bind (run row27679Orientation.signs 26 0xa187a165a673a352a821a365a165a67353412130a397763254719741827032709140617375635263914390438043734170414031)) = box27679_2_gram116_run0 := by decide +kernel

private theorem box27679_2_gram116_run : box27679_2_gram115_left.bind (run row27679Orientation.signs 26 0xa187a165a673a352a821a365a165a67353412130a397763254719741827032709140617375635263914390438043734170414031) = box27679_2_gram116_run0 :=
  box27679_2_gram116_run0_eq

def box27679_2_gram116 : Tree 12 := .close 26 0xa187a165a673a352a821a365a165a67353412130a397763254719741827032709140617375635263914390438043734170414031
private theorem box27679_2_gram116_checked : box27679_2_gram116.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram115_left = true :=
  Tree.checkToFrom_close_eq box27679_2_gram116_run (by decide +kernel)

private def box27679_2_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram115_right.bind (run row27679Orientation.signs 21 0xa781a87181a7a187a165a67361737632a8218270327021303210a165a673617321738043734170414031))).map Grid.toRows)
private def box27679_2_gram117_run0 : Option (Grid 12) := box27679_2_gram117_run0Rows.map Grid.ofRows
private theorem box27679_2_gram117_run0_eq : (box27679_2_gram115_right.bind (run row27679Orientation.signs 21 0xa781a87181a7a187a165a67361737632a8218270327021303210a165a673617321738043734170414031)) = box27679_2_gram117_run0 := by decide +kernel

private theorem box27679_2_gram117_run : box27679_2_gram115_right.bind (run row27679Orientation.signs 21 0xa781a87181a7a187a165a67361737632a8218270327021303210a165a673617321738043734170414031) = box27679_2_gram117_run0 :=
  box27679_2_gram117_run0_eq

def box27679_2_gram117 : Tree 12 := .close 21 0xa781a87181a7a187a165a67361737632a8218270327021303210a165a673617321738043734170414031
private theorem box27679_2_gram117_checked : box27679_2_gram117.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram115_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram117_run (by decide +kernel)

def box27679_2_gram115 : Tree 12 := .split 7 0x763232707031a397a38797417341 3 4 (173076533585504) box27679_2_gram116 box27679_2_gram117
private theorem box27679_2_gram115_checked : box27679_2_gram115.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram114_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram115_run box27679_2_gram115_left_eq box27679_2_gram115_right_eq box27679_2_gram116_checked box27679_2_gram117_checked

private def box27679_2_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram114_right.bind (run row27679Orientation.signs 26 0xa187a165a6737632a821a32121303210a165a6736173217376328270213032102173807332702130a397a3879741734170417031))).map Grid.toRows)
private def box27679_2_gram118_run0 : Option (Grid 12) := box27679_2_gram118_run0Rows.map Grid.ofRows
private theorem box27679_2_gram118_run0_eq : (box27679_2_gram114_right.bind (run row27679Orientation.signs 26 0xa187a165a6737632a821a32121303210a165a6736173217376328270213032102173807332702130a397a3879741734170417031)) = box27679_2_gram118_run0 := by decide +kernel

private theorem box27679_2_gram118_run : box27679_2_gram114_right.bind (run row27679Orientation.signs 26 0xa187a165a6737632a821a32121303210a165a6736173217376328270213032102173807332702130a397a3879741734170417031) = box27679_2_gram118_run0 :=
  box27679_2_gram118_run0_eq

def box27679_2_gram118 : Tree 12 := .close 26 0xa187a165a6737632a821a32121303210a165a6736173217376328270213032102173807332702130a397a3879741734170417031
private theorem box27679_2_gram118_checked : box27679_2_gram118.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram114_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram118_run (by decide +kernel)

def box27679_2_gram114 : Tree 12 := .split 5 0x32709140914390434031 1 7 (-69386648495416) box27679_2_gram115 box27679_2_gram118
private theorem box27679_2_gram114_checked : box27679_2_gram114.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram113_left = true :=
  Tree.checkToFrom_split_eq box27679_2_gram114_run box27679_2_gram114_left_eq box27679_2_gram114_right_eq box27679_2_gram115_checked box27679_2_gram118_checked

private def box27679_2_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_2_gram113_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_2_gram119_run0 : Option (Grid 12) := box27679_2_gram119_run0Rows.map Grid.ofRows
private theorem box27679_2_gram119_run0_eq : (box27679_2_gram113_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_2_gram119_run0 := by decide +kernel

private theorem box27679_2_gram119_run : box27679_2_gram113_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_2_gram119_run0 :=
  box27679_2_gram119_run0_eq

def box27679_2_gram119 : Tree 12 := .close 1 0x7043
private theorem box27679_2_gram119_checked : box27679_2_gram119.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram113_right = true :=
  Tree.checkToFrom_close_eq box27679_2_gram119_run (by decide +kernel)

def box27679_2_gram113 : Tree 12 := .split 2 0x70317341 3 4 (181917721669656) box27679_2_gram114 box27679_2_gram119
private theorem box27679_2_gram113_checked : box27679_2_gram113.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram103_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram113_run box27679_2_gram113_left_eq box27679_2_gram113_right_eq box27679_2_gram114_checked box27679_2_gram119_checked

def box27679_2_gram103 : Tree 12 := .split 0 0x0 1 7 (-80113272209722) box27679_2_gram104 box27679_2_gram113
theorem box27679_2_gram103_checked : box27679_2_gram103.checkToFrom row27679Orientation.signs (fun _ => false) box27679_2_gram69_right = true :=
  Tree.checkToFrom_split_eq box27679_2_gram103_run box27679_2_gram103_left_eq box27679_2_gram103_right_eq box27679_2_gram104_checked box27679_2_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
