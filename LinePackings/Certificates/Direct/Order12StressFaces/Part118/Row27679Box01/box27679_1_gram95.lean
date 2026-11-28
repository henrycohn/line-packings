module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.Bounds

/-! # Gram checks for row 27679 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_1_gram95_run : box27679_1_gram63_right.bind (run row27679Orientation.signs 0 0x0) = box27679_1_gram63_right :=
  run_from_zero row27679Orientation.signs 0 box27679_1_gram63_right

private def box27679_1_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram63_right 0 0 1 7 (-80025566347091) false).map Grid.toRows)
private def box27679_1_gram95_left : Option (Grid 12) := box27679_1_gram95_leftRows.map Grid.ofRows
private theorem box27679_1_gram95_left_eq : splitChild? row27679Orientation.signs box27679_1_gram63_right 0 0 1 7 (-80025566347091) false = box27679_1_gram95_left := by decide +kernel

private def box27679_1_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram63_right 0 0 1 7 (-80025566347091) true).map Grid.toRows)
private def box27679_1_gram95_right : Option (Grid 12) := box27679_1_gram95_rightRows.map Grid.ofRows
private theorem box27679_1_gram95_right_eq : splitChild? row27679Orientation.signs box27679_1_gram63_right 0 0 1 7 (-80025566347091) true = box27679_1_gram95_right := by decide +kernel

private theorem box27679_1_gram96_run : box27679_1_gram95_left.bind (run row27679Orientation.signs 0 0x0) = box27679_1_gram95_left :=
  run_from_zero row27679Orientation.signs 0 box27679_1_gram95_left

private def box27679_1_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram95_left 0 0 3 4 (183149064239045) false).map Grid.toRows)
private def box27679_1_gram96_left : Option (Grid 12) := box27679_1_gram96_leftRows.map Grid.ofRows
private theorem box27679_1_gram96_left_eq : splitChild? row27679Orientation.signs box27679_1_gram95_left 0 0 3 4 (183149064239045) false = box27679_1_gram96_left := by decide +kernel

private def box27679_1_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram95_left 0 0 3 4 (183149064239045) true).map Grid.toRows)
private def box27679_1_gram96_right : Option (Grid 12) := box27679_1_gram96_rightRows.map Grid.ofRows
private theorem box27679_1_gram96_right_eq : splitChild? row27679Orientation.signs box27679_1_gram95_left 0 0 3 4 (183149064239045) true = box27679_1_gram96_right := by decide +kernel

private def box27679_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram96_left.bind (run row27679Orientation.signs 3 0x914091434031))).map Grid.toRows)
private def box27679_1_gram97_run0 : Option (Grid 12) := box27679_1_gram97_run0Rows.map Grid.ofRows
private theorem box27679_1_gram97_run0_eq : (box27679_1_gram96_left.bind (run row27679Orientation.signs 3 0x914091434031)) = box27679_1_gram97_run0 := by decide +kernel

private theorem box27679_1_gram97_run : box27679_1_gram96_left.bind (run row27679Orientation.signs 3 0x914091434031) = box27679_1_gram97_run0 :=
  box27679_1_gram97_run0_eq

private def box27679_1_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram97_run0 0 0 1 7 (-90916371700000) false).map Grid.toRows)
private def box27679_1_gram97_left : Option (Grid 12) := box27679_1_gram97_leftRows.map Grid.ofRows
private theorem box27679_1_gram97_left_eq : splitChild? row27679Orientation.signs box27679_1_gram97_run0 0 0 1 7 (-90916371700000) false = box27679_1_gram97_left := by decide +kernel

private def box27679_1_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram97_run0 0 0 1 7 (-90916371700000) true).map Grid.toRows)
private def box27679_1_gram97_right : Option (Grid 12) := box27679_1_gram97_rightRows.map Grid.ofRows
private theorem box27679_1_gram97_right_eq : splitChild? row27679Orientation.signs box27679_1_gram97_run0 0 0 1 7 (-90916371700000) true = box27679_1_gram97_right := by decide +kernel

private theorem box27679_1_gram98_run : box27679_1_gram97_left.bind (run row27679Orientation.signs 0 0x0) = box27679_1_gram97_left :=
  run_from_zero row27679Orientation.signs 0 box27679_1_gram97_left

private def box27679_1_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram97_left 0 0 3 4 (173460568043517) false).map Grid.toRows)
private def box27679_1_gram98_left : Option (Grid 12) := box27679_1_gram98_leftRows.map Grid.ofRows
private theorem box27679_1_gram98_left_eq : splitChild? row27679Orientation.signs box27679_1_gram97_left 0 0 3 4 (173460568043517) false = box27679_1_gram98_left := by decide +kernel

private def box27679_1_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram97_left 0 0 3 4 (173460568043517) true).map Grid.toRows)
private def box27679_1_gram98_right : Option (Grid 12) := box27679_1_gram98_rightRows.map Grid.ofRows
private theorem box27679_1_gram98_right_eq : splitChild? row27679Orientation.signs box27679_1_gram97_left 0 0 3 4 (173460568043517) true = box27679_1_gram98_right := by decide +kernel

private def box27679_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram98_left.bind (run row27679Orientation.signs 30 0xa781a871a82181a7a165a673a132a321a397a387a132a971a821a165a673a39761978273217376329741327097409140a38791439043734170414031))).map Grid.toRows)
private def box27679_1_gram99_run0 : Option (Grid 12) := box27679_1_gram99_run0Rows.map Grid.ofRows
private theorem box27679_1_gram99_run0_eq : (box27679_1_gram98_left.bind (run row27679Orientation.signs 30 0xa781a871a82181a7a165a673a132a321a397a387a132a971a821a165a673a39761978273217376329741327097409140a38791439043734170414031)) = box27679_1_gram99_run0 := by decide +kernel

private theorem box27679_1_gram99_run : box27679_1_gram98_left.bind (run row27679Orientation.signs 30 0xa781a871a82181a7a165a673a132a321a397a387a132a971a821a165a673a39761978273217376329741327097409140a38791439043734170414031) = box27679_1_gram99_run0 :=
  box27679_1_gram99_run0_eq

def box27679_1_gram99 : Tree 12 := .close 30 0xa781a871a82181a7a165a673a132a321a397a387a132a971a821a165a673a39761978273217376329741327097409140a38791439043734170414031
private theorem box27679_1_gram99_checked : box27679_1_gram99.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram98_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram99_run (by decide +kernel)

private def box27679_1_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram98_right.bind (run row27679Orientation.signs 31 0x71baa1b8b1a7a165a673a132b781b190a897a3976197b0842173763297419831b49032709140a387b084b193819384739843914390438043734170414031))).map Grid.toRows)
private def box27679_1_gram100_run0 : Option (Grid 12) := box27679_1_gram100_run0Rows.map Grid.ofRows
private theorem box27679_1_gram100_run0_eq : (box27679_1_gram98_right.bind (run row27679Orientation.signs 31 0x71baa1b8b1a7a165a673a132b781b190a897a3976197b0842173763297419831b49032709140a387b084b193819384739843914390438043734170414031)) = box27679_1_gram100_run0 := by decide +kernel

private theorem box27679_1_gram100_run : box27679_1_gram98_right.bind (run row27679Orientation.signs 31 0x71baa1b8b1a7a165a673a132b781b190a897a3976197b0842173763297419831b49032709140a387b084b193819384739843914390438043734170414031) = box27679_1_gram100_run0 :=
  box27679_1_gram100_run0_eq

def box27679_1_gram100 : Tree 12 := .close 31 0x71baa1b8b1a7a165a673a132b781b190a897a3976197b0842173763297419831b49032709140a387b084b193819384739843914390438043734170414031
private theorem box27679_1_gram100_checked : box27679_1_gram100.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram98_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram100_run (by decide +kernel)

def box27679_1_gram98 : Tree 12 := .split 0 0x0 3 4 (173460568043517) box27679_1_gram99 box27679_1_gram100
private theorem box27679_1_gram98_checked : box27679_1_gram98.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram97_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram98_run box27679_1_gram98_left_eq box27679_1_gram98_right_eq box27679_1_gram99_checked box27679_1_gram100_checked

private def box27679_1_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram97_right.bind (run row27679Orientation.signs 5 0x3270a397974173417041))).map Grid.toRows)
private def box27679_1_gram101_run0 : Option (Grid 12) := box27679_1_gram101_run0Rows.map Grid.ofRows
private theorem box27679_1_gram101_run0_eq : (box27679_1_gram97_right.bind (run row27679Orientation.signs 5 0x3270a397974173417041)) = box27679_1_gram101_run0 := by decide +kernel

private theorem box27679_1_gram101_run : box27679_1_gram97_right.bind (run row27679Orientation.signs 5 0x3270a397974173417041) = box27679_1_gram101_run0 :=
  box27679_1_gram101_run0_eq

private def box27679_1_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram101_run0 0 0 3 4 (173460568043517) false).map Grid.toRows)
private def box27679_1_gram101_left : Option (Grid 12) := box27679_1_gram101_leftRows.map Grid.ofRows
private theorem box27679_1_gram101_left_eq : splitChild? row27679Orientation.signs box27679_1_gram101_run0 0 0 3 4 (173460568043517) false = box27679_1_gram101_left := by decide +kernel

private def box27679_1_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram101_run0 0 0 3 4 (173460568043517) true).map Grid.toRows)
private def box27679_1_gram101_right : Option (Grid 12) := box27679_1_gram101_rightRows.map Grid.ofRows
private theorem box27679_1_gram101_right_eq : splitChild? row27679Orientation.signs box27679_1_gram101_run0 0 0 3 4 (173460568043517) true = box27679_1_gram101_right := by decide +kernel

private def box27679_1_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram101_left.bind (run row27679Orientation.signs 32 0xa187a165a673a173a863a653a3525341a821a321a165a673a13286715471a3976197617321737563526386727632974132709140a38791439043734170414031))).map Grid.toRows)
private def box27679_1_gram102_run0 : Option (Grid 12) := box27679_1_gram102_run0Rows.map Grid.ofRows
private theorem box27679_1_gram102_run0_eq : (box27679_1_gram101_left.bind (run row27679Orientation.signs 32 0xa187a165a673a173a863a653a3525341a821a321a165a673a13286715471a3976197617321737563526386727632974132709140a38791439043734170414031)) = box27679_1_gram102_run0 := by decide +kernel

private theorem box27679_1_gram102_run : box27679_1_gram101_left.bind (run row27679Orientation.signs 32 0xa187a165a673a173a863a653a3525341a821a321a165a673a13286715471a3976197617321737563526386727632974132709140a38791439043734170414031) = box27679_1_gram102_run0 :=
  box27679_1_gram102_run0_eq

def box27679_1_gram102 : Tree 12 := .close 32 0xa187a165a673a173a863a653a3525341a821a321a165a673a13286715471a3976197617321737563526386727632974132709140a38791439043734170414031
private theorem box27679_1_gram102_checked : box27679_1_gram102.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram101_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram102_run (by decide +kernel)

private def box27679_1_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram101_right.bind (run row27679Orientation.signs 24 0x719661a5a673a173a352a321a397a165a6736173217352637632a132974132709140a387217391439043734170414031))).map Grid.toRows)
private def box27679_1_gram103_run0 : Option (Grid 12) := box27679_1_gram103_run0Rows.map Grid.ofRows
private theorem box27679_1_gram103_run0_eq : (box27679_1_gram101_right.bind (run row27679Orientation.signs 24 0x719661a5a673a173a352a321a397a165a6736173217352637632a132974132709140a387217391439043734170414031)) = box27679_1_gram103_run0 := by decide +kernel

private theorem box27679_1_gram103_run : box27679_1_gram101_right.bind (run row27679Orientation.signs 24 0x719661a5a673a173a352a321a397a165a6736173217352637632a132974132709140a387217391439043734170414031) = box27679_1_gram103_run0 :=
  box27679_1_gram103_run0_eq

def box27679_1_gram103 : Tree 12 := .close 24 0x719661a5a673a173a352a321a397a165a6736173217352637632a132974132709140a387217391439043734170414031
private theorem box27679_1_gram103_checked : box27679_1_gram103.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram101_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram103_run (by decide +kernel)

def box27679_1_gram101 : Tree 12 := .split 5 0x3270a397974173417041 3 4 (173460568043517) box27679_1_gram102 box27679_1_gram103
private theorem box27679_1_gram101_checked : box27679_1_gram101.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram97_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram101_run box27679_1_gram101_left_eq box27679_1_gram101_right_eq box27679_1_gram102_checked box27679_1_gram103_checked

def box27679_1_gram97 : Tree 12 := .split 3 0x914091434031 1 7 (-90916371700000) box27679_1_gram98 box27679_1_gram101
private theorem box27679_1_gram97_checked : box27679_1_gram97.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram96_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram97_run box27679_1_gram97_left_eq box27679_1_gram97_right_eq box27679_1_gram98_checked box27679_1_gram101_checked

private def box27679_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram96_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_1_gram104_run0 : Option (Grid 12) := box27679_1_gram104_run0Rows.map Grid.ofRows
private theorem box27679_1_gram104_run0_eq : (box27679_1_gram96_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_1_gram104_run0 := by decide +kernel

private theorem box27679_1_gram104_run : box27679_1_gram96_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_1_gram104_run0 :=
  box27679_1_gram104_run0_eq

def box27679_1_gram104 : Tree 12 := .close 1 0x7043
private theorem box27679_1_gram104_checked : box27679_1_gram104.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram96_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram104_run (by decide +kernel)

def box27679_1_gram96 : Tree 12 := .split 0 0x0 3 4 (183149064239045) box27679_1_gram97 box27679_1_gram104
private theorem box27679_1_gram96_checked : box27679_1_gram96.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram95_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram96_run box27679_1_gram96_left_eq box27679_1_gram96_right_eq box27679_1_gram97_checked box27679_1_gram104_checked

private def box27679_1_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram95_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_1_gram105_run0 : Option (Grid 12) := box27679_1_gram105_run0Rows.map Grid.ofRows
private theorem box27679_1_gram105_run0_eq : (box27679_1_gram95_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_1_gram105_run0 := by decide +kernel

private theorem box27679_1_gram105_run : box27679_1_gram95_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_1_gram105_run0 :=
  box27679_1_gram105_run0_eq

private def box27679_1_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram105_run0 0 0 3 4 (182387958941324) false).map Grid.toRows)
private def box27679_1_gram105_left : Option (Grid 12) := box27679_1_gram105_leftRows.map Grid.ofRows
private theorem box27679_1_gram105_left_eq : splitChild? row27679Orientation.signs box27679_1_gram105_run0 0 0 3 4 (182387958941324) false = box27679_1_gram105_left := by decide +kernel

private def box27679_1_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram105_run0 0 0 3 4 (182387958941324) true).map Grid.toRows)
private def box27679_1_gram105_right : Option (Grid 12) := box27679_1_gram105_rightRows.map Grid.ofRows
private theorem box27679_1_gram105_right_eq : splitChild? row27679Orientation.signs box27679_1_gram105_run0 0 0 3 4 (182387958941324) true = box27679_1_gram105_right := by decide +kernel

private def box27679_1_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram105_left.bind (run row27679Orientation.signs 6 0x213032709140914390434031))).map Grid.toRows)
private def box27679_1_gram106_run0 : Option (Grid 12) := box27679_1_gram106_run0Rows.map Grid.ofRows
private theorem box27679_1_gram106_run0_eq : (box27679_1_gram105_left.bind (run row27679Orientation.signs 6 0x213032709140914390434031)) = box27679_1_gram106_run0 := by decide +kernel

private theorem box27679_1_gram106_run : box27679_1_gram105_left.bind (run row27679Orientation.signs 6 0x213032709140914390434031) = box27679_1_gram106_run0 :=
  box27679_1_gram106_run0_eq

private def box27679_1_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram106_run0 0 0 1 7 (-69134760994183) false).map Grid.toRows)
private def box27679_1_gram106_left : Option (Grid 12) := box27679_1_gram106_leftRows.map Grid.ofRows
private theorem box27679_1_gram106_left_eq : splitChild? row27679Orientation.signs box27679_1_gram106_run0 0 0 1 7 (-69134760994183) false = box27679_1_gram106_left := by decide +kernel

private def box27679_1_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram106_run0 0 0 1 7 (-69134760994183) true).map Grid.toRows)
private def box27679_1_gram106_right : Option (Grid 12) := box27679_1_gram106_rightRows.map Grid.ofRows
private theorem box27679_1_gram106_right_eq : splitChild? row27679Orientation.signs box27679_1_gram106_run0 0 0 1 7 (-69134760994183) true = box27679_1_gram106_right := by decide +kernel

private def box27679_1_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram106_left.bind (run row27679Orientation.signs 9 0x54717563763232707031a397a38797417341))).map Grid.toRows)
private def box27679_1_gram107_run0 : Option (Grid 12) := box27679_1_gram107_run0Rows.map Grid.ofRows
private theorem box27679_1_gram107_run0_eq : (box27679_1_gram106_left.bind (run row27679Orientation.signs 9 0x54717563763232707031a397a38797417341)) = box27679_1_gram107_run0 := by decide +kernel

private theorem box27679_1_gram107_run : box27679_1_gram106_left.bind (run row27679Orientation.signs 9 0x54717563763232707031a397a38797417341) = box27679_1_gram107_run0 :=
  box27679_1_gram107_run0_eq

private def box27679_1_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram107_run0 0 0 3 4 (173080015394657) false).map Grid.toRows)
private def box27679_1_gram107_left : Option (Grid 12) := box27679_1_gram107_leftRows.map Grid.ofRows
private theorem box27679_1_gram107_left_eq : splitChild? row27679Orientation.signs box27679_1_gram107_run0 0 0 3 4 (173080015394657) false = box27679_1_gram107_left := by decide +kernel

private def box27679_1_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram107_run0 0 0 3 4 (173080015394657) true).map Grid.toRows)
private def box27679_1_gram107_right : Option (Grid 12) := box27679_1_gram107_rightRows.map Grid.ofRows
private theorem box27679_1_gram107_right_eq : splitChild? row27679Orientation.signs box27679_1_gram107_run0 0 0 3 4 (173080015394657) true = box27679_1_gram107_right := by decide +kernel

private def box27679_1_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram107_left.bind (run row27679Orientation.signs 32 0x217676a561a521a5a67575a352a3a673a17375635263a6535341a387a365a165a67354715341a8212130a397a1658193a6738273617321737563763254719741827032709140756398439143904380437341534170414031))).map Grid.toRows)
private def box27679_1_gram108_run0 : Option (Grid 12) := box27679_1_gram108_run0Rows.map Grid.ofRows
private theorem box27679_1_gram108_run0_eq : (box27679_1_gram107_left.bind (run row27679Orientation.signs 32 0x217676a561a521a5a67575a352a3a673a17375635263a6535341a387a365a165a67354715341a8212130a397a1658193a6738273617321737563763254719741827032709140756398439143904380437341534170414031)) = box27679_1_gram108_run0 := by decide +kernel

private def box27679_1_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram108_run0.bind (run row27679Orientation.signs 12 0x217676a561a521a5a67575a352a3a673a17375635263a653))).map Grid.toRows)
private def box27679_1_gram108_run32 : Option (Grid 12) := box27679_1_gram108_run32Rows.map Grid.ofRows
private theorem box27679_1_gram108_run32_eq : (box27679_1_gram108_run0.bind (run row27679Orientation.signs 12 0x217676a561a521a5a67575a352a3a673a17375635263a653)) = box27679_1_gram108_run32 := by decide +kernel

private theorem box27679_1_gram108_run : box27679_1_gram107_left.bind (run row27679Orientation.signs 44 0x217676a561a521a5a67575a352a3a673a17375635263a6535341a387a365a165a67354715341a8212130a397a1658193a6738273617321737563763254719741827032709140756398439143904380437341534170414031) = box27679_1_gram108_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0x217676a561a521a5a67575a352a3a673a17375635263a6535341a387a365a165a67354715341a8212130a397a1658193a6738273617321737563763254719741827032709140756398439143904380437341534170414031 box27679_1_gram108_run0_eq (box27679_1_gram108_run32_eq)

def box27679_1_gram108 : Tree 12 := .close 44 0x217676a561a521a5a67575a352a3a673a17375635263a6535341a387a365a165a67354715341a8212130a397a1658193a6738273617321737563763254719741827032709140756398439143904380437341534170414031
private theorem box27679_1_gram108_checked : box27679_1_gram108.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram107_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram108_run (by decide +kernel)

private def box27679_1_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram107_right.bind (run row27679Orientation.signs 23 0x75a1a187a165a673617375637632a132a8218270327021303210a387a165a6738273617321738043734170414031))).map Grid.toRows)
private def box27679_1_gram109_run0 : Option (Grid 12) := box27679_1_gram109_run0Rows.map Grid.ofRows
private theorem box27679_1_gram109_run0_eq : (box27679_1_gram107_right.bind (run row27679Orientation.signs 23 0x75a1a187a165a673617375637632a132a8218270327021303210a387a165a6738273617321738043734170414031)) = box27679_1_gram109_run0 := by decide +kernel

private theorem box27679_1_gram109_run : box27679_1_gram107_right.bind (run row27679Orientation.signs 23 0x75a1a187a165a673617375637632a132a8218270327021303210a387a165a6738273617321738043734170414031) = box27679_1_gram109_run0 :=
  box27679_1_gram109_run0_eq

def box27679_1_gram109 : Tree 12 := .close 23 0x75a1a187a165a673617375637632a132a8218270327021303210a387a165a6738273617321738043734170414031
private theorem box27679_1_gram109_checked : box27679_1_gram109.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram107_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram109_run (by decide +kernel)

def box27679_1_gram107 : Tree 12 := .split 9 0x54717563763232707031a397a38797417341 3 4 (173080015394657) box27679_1_gram108 box27679_1_gram109
private theorem box27679_1_gram107_checked : box27679_1_gram107.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram106_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram107_run box27679_1_gram107_left_eq box27679_1_gram107_right_eq box27679_1_gram108_checked box27679_1_gram109_checked

private def box27679_1_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram106_right.bind (run row27679Orientation.signs 28 0xa781a87181a7a187a165a67361737632a8213210a165a6738273617321737632213032102173327021303210a397a3872173974173417031))).map Grid.toRows)
private def box27679_1_gram110_run0 : Option (Grid 12) := box27679_1_gram110_run0Rows.map Grid.ofRows
private theorem box27679_1_gram110_run0_eq : (box27679_1_gram106_right.bind (run row27679Orientation.signs 28 0xa781a87181a7a187a165a67361737632a8213210a165a6738273617321737632213032102173327021303210a397a3872173974173417031)) = box27679_1_gram110_run0 := by decide +kernel

private theorem box27679_1_gram110_run : box27679_1_gram106_right.bind (run row27679Orientation.signs 28 0xa781a87181a7a187a165a67361737632a8213210a165a6738273617321737632213032102173327021303210a397a3872173974173417031) = box27679_1_gram110_run0 :=
  box27679_1_gram110_run0_eq

def box27679_1_gram110 : Tree 12 := .close 28 0xa781a87181a7a187a165a67361737632a8213210a165a6738273617321737632213032102173327021303210a397a3872173974173417031
private theorem box27679_1_gram110_checked : box27679_1_gram110.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram106_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram110_run (by decide +kernel)

def box27679_1_gram106 : Tree 12 := .split 6 0x213032709140914390434031 1 7 (-69134760994183) box27679_1_gram107 box27679_1_gram110
private theorem box27679_1_gram106_checked : box27679_1_gram106.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram105_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram106_run box27679_1_gram106_left_eq box27679_1_gram106_right_eq box27679_1_gram107_checked box27679_1_gram110_checked

private def box27679_1_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram105_right.bind (run row27679Orientation.signs 1 0x4183))).map Grid.toRows)
private def box27679_1_gram111_run0 : Option (Grid 12) := box27679_1_gram111_run0Rows.map Grid.ofRows
private theorem box27679_1_gram111_run0_eq : (box27679_1_gram105_right.bind (run row27679Orientation.signs 1 0x4183)) = box27679_1_gram111_run0 := by decide +kernel

private theorem box27679_1_gram111_run : box27679_1_gram105_right.bind (run row27679Orientation.signs 1 0x4183) = box27679_1_gram111_run0 :=
  box27679_1_gram111_run0_eq

def box27679_1_gram111 : Tree 12 := .close 1 0x4183
private theorem box27679_1_gram111_checked : box27679_1_gram111.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram105_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram111_run (by decide +kernel)

def box27679_1_gram105 : Tree 12 := .split 2 0x70317341 3 4 (182387958941324) box27679_1_gram106 box27679_1_gram111
private theorem box27679_1_gram105_checked : box27679_1_gram105.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram95_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram105_run box27679_1_gram105_left_eq box27679_1_gram105_right_eq box27679_1_gram106_checked box27679_1_gram111_checked

def box27679_1_gram95 : Tree 12 := .split 0 0x0 1 7 (-80025566347091) box27679_1_gram96 box27679_1_gram105
theorem box27679_1_gram95_checked : box27679_1_gram95.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram63_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram95_run box27679_1_gram95_left_eq box27679_1_gram95_right_eq box27679_1_gram96_checked box27679_1_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
