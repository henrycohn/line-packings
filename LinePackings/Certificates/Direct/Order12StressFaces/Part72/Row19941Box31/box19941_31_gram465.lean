module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_31_gram465_run : box19941_31_gram211_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram211_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram211_right

private def box19941_31_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram211_right 0 0 3 11 (-75244292508353) false).map Grid.toRows)
private def box19941_31_gram465_left : Option (Grid 12) := box19941_31_gram465_leftRows.map Grid.ofRows
private theorem box19941_31_gram465_left_eq : splitChild? row19941Orientation.signs box19941_31_gram211_right 0 0 3 11 (-75244292508353) false = box19941_31_gram465_left := by decide +kernel

private def box19941_31_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram211_right 0 0 3 11 (-75244292508353) true).map Grid.toRows)
private def box19941_31_gram465_right : Option (Grid 12) := box19941_31_gram465_rightRows.map Grid.ofRows
private theorem box19941_31_gram465_right_eq : splitChild? row19941Orientation.signs box19941_31_gram211_right 0 0 3 11 (-75244292508353) true = box19941_31_gram465_right := by decide +kernel

private theorem box19941_31_gram466_run : box19941_31_gram465_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram465_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram465_left

private def box19941_31_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram465_left 0 0 4 11 (164880669269076) false).map Grid.toRows)
private def box19941_31_gram466_left : Option (Grid 12) := box19941_31_gram466_leftRows.map Grid.ofRows
private theorem box19941_31_gram466_left_eq : splitChild? row19941Orientation.signs box19941_31_gram465_left 0 0 4 11 (164880669269076) false = box19941_31_gram466_left := by decide +kernel

private def box19941_31_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram465_left 0 0 4 11 (164880669269076) true).map Grid.toRows)
private def box19941_31_gram466_right : Option (Grid 12) := box19941_31_gram466_rightRows.map Grid.ofRows
private theorem box19941_31_gram466_right_eq : splitChild? row19941Orientation.signs box19941_31_gram465_left 0 0 4 11 (164880669269076) true = box19941_31_gram466_right := by decide +kernel

private theorem box19941_31_gram467_run : box19941_31_gram466_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram466_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram466_left

private def box19941_31_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram466_left 0 0 1 11 (75244292508352) false).map Grid.toRows)
private def box19941_31_gram467_left : Option (Grid 12) := box19941_31_gram467_leftRows.map Grid.ofRows
private theorem box19941_31_gram467_left_eq : splitChild? row19941Orientation.signs box19941_31_gram466_left 0 0 1 11 (75244292508352) false = box19941_31_gram467_left := by decide +kernel

private def box19941_31_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram466_left 0 0 1 11 (75244292508352) true).map Grid.toRows)
private def box19941_31_gram467_right : Option (Grid 12) := box19941_31_gram467_rightRows.map Grid.ofRows
private theorem box19941_31_gram467_right_eq : splitChild? row19941Orientation.signs box19941_31_gram466_left 0 0 1 11 (75244292508352) true = box19941_31_gram467_right := by decide +kernel

private theorem box19941_31_gram468_run : box19941_31_gram467_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram467_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram467_left

private def box19941_31_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram467_left 0 0 1 11 (52835198318171) false).map Grid.toRows)
private def box19941_31_gram468_left : Option (Grid 12) := box19941_31_gram468_leftRows.map Grid.ofRows
private theorem box19941_31_gram468_left_eq : splitChild? row19941Orientation.signs box19941_31_gram467_left 0 0 1 11 (52835198318171) false = box19941_31_gram468_left := by decide +kernel

private def box19941_31_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram467_left 0 0 1 11 (52835198318171) true).map Grid.toRows)
private def box19941_31_gram468_right : Option (Grid 12) := box19941_31_gram468_rightRows.map Grid.ofRows
private theorem box19941_31_gram468_right_eq : splitChild? row19941Orientation.signs box19941_31_gram467_left 0 0 1 11 (52835198318171) true = box19941_31_gram468_right := by decide +kernel

private def box19941_31_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram468_left.bind (run row19941Orientation.signs 10 0x652063206052504140b1b031a1b4b05254b1b251))).map Grid.toRows)
private def box19941_31_gram469_run0 : Option (Grid 12) := box19941_31_gram469_run0Rows.map Grid.ofRows
private theorem box19941_31_gram469_run0_eq : (box19941_31_gram468_left.bind (run row19941Orientation.signs 10 0x652063206052504140b1b031a1b4b05254b1b251)) = box19941_31_gram469_run0 := by decide +kernel

private theorem box19941_31_gram469_run : box19941_31_gram468_left.bind (run row19941Orientation.signs 10 0x652063206052504140b1b031a1b4b05254b1b251) = box19941_31_gram469_run0 :=
  box19941_31_gram469_run0_eq

private def box19941_31_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram469_run0 0 0 3 11 (-97653386698534) false).map Grid.toRows)
private def box19941_31_gram469_left : Option (Grid 12) := box19941_31_gram469_leftRows.map Grid.ofRows
private theorem box19941_31_gram469_left_eq : splitChild? row19941Orientation.signs box19941_31_gram469_run0 0 0 3 11 (-97653386698534) false = box19941_31_gram469_left := by decide +kernel

private def box19941_31_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram469_run0 0 0 3 11 (-97653386698534) true).map Grid.toRows)
private def box19941_31_gram469_right : Option (Grid 12) := box19941_31_gram469_rightRows.map Grid.ofRows
private theorem box19941_31_gram469_right_eq : splitChild? row19941Orientation.signs box19941_31_gram469_run0 0 0 3 11 (-97653386698534) true = box19941_31_gram469_right := by decide +kernel

private def box19941_31_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram469_left.bind (run row19941Orientation.signs 1 0xb210))).map Grid.toRows)
private def box19941_31_gram470_run0 : Option (Grid 12) := box19941_31_gram470_run0Rows.map Grid.ofRows
private theorem box19941_31_gram470_run0_eq : (box19941_31_gram469_left.bind (run row19941Orientation.signs 1 0xb210)) = box19941_31_gram470_run0 := by decide +kernel

private theorem box19941_31_gram470_run : box19941_31_gram469_left.bind (run row19941Orientation.signs 1 0xb210) = box19941_31_gram470_run0 :=
  box19941_31_gram470_run0_eq

private def box19941_31_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram470_run0 0 0 4 11 (142471575078895) false).map Grid.toRows)
private def box19941_31_gram470_left : Option (Grid 12) := box19941_31_gram470_leftRows.map Grid.ofRows
private theorem box19941_31_gram470_left_eq : splitChild? row19941Orientation.signs box19941_31_gram470_run0 0 0 4 11 (142471575078895) false = box19941_31_gram470_left := by decide +kernel

private def box19941_31_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram470_run0 0 0 4 11 (142471575078895) true).map Grid.toRows)
private def box19941_31_gram470_right : Option (Grid 12) := box19941_31_gram470_rightRows.map Grid.ofRows
private theorem box19941_31_gram470_right_eq : splitChild? row19941Orientation.signs box19941_31_gram470_run0 0 0 4 11 (142471575078895) true = box19941_31_gram470_right := by decide +kernel

private def box19941_31_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram470_left.bind (run row19941Orientation.signs 6 0x43b774b575b371b3b7a1a1b4))).map Grid.toRows)
private def box19941_31_gram471_run0 : Option (Grid 12) := box19941_31_gram471_run0Rows.map Grid.ofRows
private theorem box19941_31_gram471_run0_eq : (box19941_31_gram470_left.bind (run row19941Orientation.signs 6 0x43b774b575b371b3b7a1a1b4)) = box19941_31_gram471_run0 := by decide +kernel

private theorem box19941_31_gram471_run : box19941_31_gram470_left.bind (run row19941Orientation.signs 6 0x43b774b575b371b3b7a1a1b4) = box19941_31_gram471_run0 :=
  box19941_31_gram471_run0_eq

private def box19941_31_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram471_run0 0 0 1 11 (41630651223080) false).map Grid.toRows)
private def box19941_31_gram471_left : Option (Grid 12) := box19941_31_gram471_leftRows.map Grid.ofRows
private theorem box19941_31_gram471_left_eq : splitChild? row19941Orientation.signs box19941_31_gram471_run0 0 0 1 11 (41630651223080) false = box19941_31_gram471_left := by decide +kernel

private def box19941_31_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram471_run0 0 0 1 11 (41630651223080) true).map Grid.toRows)
private def box19941_31_gram471_right : Option (Grid 12) := box19941_31_gram471_rightRows.map Grid.ofRows
private theorem box19941_31_gram471_right_eq : splitChild? row19941Orientation.signs box19941_31_gram471_run0 0 0 1 11 (41630651223080) true = box19941_31_gram471_right := by decide +kernel

private def box19941_31_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram471_left.bind (run row19941Orientation.signs 7 0xb45353626532324042b554b143b1))).map Grid.toRows)
private def box19941_31_gram472_run0 : Option (Grid 12) := box19941_31_gram472_run0Rows.map Grid.ofRows
private theorem box19941_31_gram472_run0_eq : (box19941_31_gram471_left.bind (run row19941Orientation.signs 7 0xb45353626532324042b554b143b1)) = box19941_31_gram472_run0 := by decide +kernel

private theorem box19941_31_gram472_run : box19941_31_gram471_left.bind (run row19941Orientation.signs 7 0xb45353626532324042b554b143b1) = box19941_31_gram472_run0 :=
  box19941_31_gram472_run0_eq

def box19941_31_gram472 : Tree 12 := .close 7 0xb45353626532324042b554b143b1
private theorem box19941_31_gram472_checked : box19941_31_gram472.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram471_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram472_run (by decide +kernel)

private def box19941_31_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram471_right.bind (run row19941Orientation.signs 18 0xb47074ba70b3b073b7a14051b7307130b310a1b470b3b07374b154b170b1b7a1b051b731))).map Grid.toRows)
private def box19941_31_gram473_run0 : Option (Grid 12) := box19941_31_gram473_run0Rows.map Grid.ofRows
private theorem box19941_31_gram473_run0_eq : (box19941_31_gram471_right.bind (run row19941Orientation.signs 18 0xb47074ba70b3b073b7a14051b7307130b310a1b470b3b07374b154b170b1b7a1b051b731)) = box19941_31_gram473_run0 := by decide +kernel

private theorem box19941_31_gram473_run : box19941_31_gram471_right.bind (run row19941Orientation.signs 18 0xb47074ba70b3b073b7a14051b7307130b310a1b470b3b07374b154b170b1b7a1b051b731) = box19941_31_gram473_run0 :=
  box19941_31_gram473_run0_eq

def box19941_31_gram473 : Tree 12 := .close 18 0xb47074ba70b3b073b7a14051b7307130b310a1b470b3b07374b154b170b1b7a1b051b731
private theorem box19941_31_gram473_checked : box19941_31_gram473.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram471_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram473_run (by decide +kernel)

def box19941_31_gram471 : Tree 12 := .split 6 0x43b774b575b371b3b7a1a1b4 1 11 (41630651223080) box19941_31_gram472 box19941_31_gram473
private theorem box19941_31_gram471_checked : box19941_31_gram471.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram470_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram471_run box19941_31_gram471_left_eq box19941_31_gram471_right_eq box19941_31_gram472_checked box19941_31_gram473_checked

private def box19941_31_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram470_right.bind (run row19941Orientation.signs 12 0x403143b554b35362653243b13240431042b554b140b143b0))).map Grid.toRows)
private def box19941_31_gram474_run0 : Option (Grid 12) := box19941_31_gram474_run0Rows.map Grid.ofRows
private theorem box19941_31_gram474_run0_eq : (box19941_31_gram470_right.bind (run row19941Orientation.signs 12 0x403143b554b35362653243b13240431042b554b140b143b0)) = box19941_31_gram474_run0 := by decide +kernel

private theorem box19941_31_gram474_run : box19941_31_gram470_right.bind (run row19941Orientation.signs 12 0x403143b554b35362653243b13240431042b554b140b143b0) = box19941_31_gram474_run0 :=
  box19941_31_gram474_run0_eq

def box19941_31_gram474 : Tree 12 := .close 12 0x403143b554b35362653243b13240431042b554b140b143b0
private theorem box19941_31_gram474_checked : box19941_31_gram474.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram470_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram474_run (by decide +kernel)

def box19941_31_gram470 : Tree 12 := .split 1 0xb210 4 11 (142471575078895) box19941_31_gram471 box19941_31_gram474
private theorem box19941_31_gram470_checked : box19941_31_gram470.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram469_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram470_run box19941_31_gram470_left_eq box19941_31_gram470_right_eq box19941_31_gram471_checked box19941_31_gram474_checked

private def box19941_31_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram469_right.bind (run row19941Orientation.signs 9 0xb041b4314031431043ba43b5a3b140b1b031))).map Grid.toRows)
private def box19941_31_gram475_run0 : Option (Grid 12) := box19941_31_gram475_run0Rows.map Grid.ofRows
private theorem box19941_31_gram475_run0_eq : (box19941_31_gram469_right.bind (run row19941Orientation.signs 9 0xb041b4314031431043ba43b5a3b140b1b031)) = box19941_31_gram475_run0 := by decide +kernel

private theorem box19941_31_gram475_run : box19941_31_gram469_right.bind (run row19941Orientation.signs 9 0xb041b4314031431043ba43b5a3b140b1b031) = box19941_31_gram475_run0 :=
  box19941_31_gram475_run0_eq

def box19941_31_gram475 : Tree 12 := .close 9 0xb041b4314031431043ba43b5a3b140b1b031
private theorem box19941_31_gram475_checked : box19941_31_gram475.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram469_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram475_run (by decide +kernel)

def box19941_31_gram469 : Tree 12 := .split 10 0x652063206052504140b1b031a1b4b05254b1b251 3 11 (-97653386698534) box19941_31_gram470 box19941_31_gram475
private theorem box19941_31_gram469_checked : box19941_31_gram469.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram468_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram469_run box19941_31_gram469_left_eq box19941_31_gram469_right_eq box19941_31_gram470_checked box19941_31_gram475_checked

private theorem box19941_31_gram476_run : box19941_31_gram468_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram468_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram468_right

private def box19941_31_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram468_right 0 0 3 11 (-97653386698534) false).map Grid.toRows)
private def box19941_31_gram476_left : Option (Grid 12) := box19941_31_gram476_leftRows.map Grid.ofRows
private theorem box19941_31_gram476_left_eq : splitChild? row19941Orientation.signs box19941_31_gram468_right 0 0 3 11 (-97653386698534) false = box19941_31_gram476_left := by decide +kernel

private def box19941_31_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram468_right 0 0 3 11 (-97653386698534) true).map Grid.toRows)
private def box19941_31_gram476_right : Option (Grid 12) := box19941_31_gram476_rightRows.map Grid.ofRows
private theorem box19941_31_gram476_right_eq : splitChild? row19941Orientation.signs box19941_31_gram468_right 0 0 3 11 (-97653386698534) true = box19941_31_gram476_right := by decide +kernel

private def box19941_31_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram476_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_31_gram477_run0 : Option (Grid 12) := box19941_31_gram477_run0Rows.map Grid.ofRows
private theorem box19941_31_gram477_run0_eq : (box19941_31_gram476_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_31_gram477_run0 := by decide +kernel

private theorem box19941_31_gram477_run : box19941_31_gram476_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_31_gram477_run0 :=
  box19941_31_gram477_run0_eq

private def box19941_31_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram477_run0 0 0 4 11 (142471575078895) false).map Grid.toRows)
private def box19941_31_gram477_left : Option (Grid 12) := box19941_31_gram477_leftRows.map Grid.ofRows
private theorem box19941_31_gram477_left_eq : splitChild? row19941Orientation.signs box19941_31_gram477_run0 0 0 4 11 (142471575078895) false = box19941_31_gram477_left := by decide +kernel

private def box19941_31_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram477_run0 0 0 4 11 (142471575078895) true).map Grid.toRows)
private def box19941_31_gram477_right : Option (Grid 12) := box19941_31_gram477_rightRows.map Grid.ofRows
private theorem box19941_31_gram477_right_eq : splitChild? row19941Orientation.signs box19941_31_gram477_run0 0 0 4 11 (142471575078895) true = box19941_31_gram477_right := by decide +kernel

private theorem box19941_31_gram478_run : box19941_31_gram477_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram477_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram477_left

private def box19941_31_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram477_left 0 0 1 11 (64039745413261) false).map Grid.toRows)
private def box19941_31_gram478_left : Option (Grid 12) := box19941_31_gram478_leftRows.map Grid.ofRows
private theorem box19941_31_gram478_left_eq : splitChild? row19941Orientation.signs box19941_31_gram477_left 0 0 1 11 (64039745413261) false = box19941_31_gram478_left := by decide +kernel

private def box19941_31_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram477_left 0 0 1 11 (64039745413261) true).map Grid.toRows)
private def box19941_31_gram478_right : Option (Grid 12) := box19941_31_gram478_rightRows.map Grid.ofRows
private theorem box19941_31_gram478_right_eq : splitChild? row19941Orientation.signs box19941_31_gram477_left 0 0 1 11 (64039745413261) true = box19941_31_gram478_right := by decide +kernel

private def box19941_31_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram478_left.bind (run row19941Orientation.signs 7 0xb47575b475b3b7a174baa1b454b1))).map Grid.toRows)
private def box19941_31_gram479_run0 : Option (Grid 12) := box19941_31_gram479_run0Rows.map Grid.ofRows
private theorem box19941_31_gram479_run0_eq : (box19941_31_gram478_left.bind (run row19941Orientation.signs 7 0xb47575b475b3b7a174baa1b454b1)) = box19941_31_gram479_run0 := by decide +kernel

private theorem box19941_31_gram479_run : box19941_31_gram478_left.bind (run row19941Orientation.signs 7 0xb47575b475b3b7a174baa1b454b1) = box19941_31_gram479_run0 :=
  box19941_31_gram479_run0_eq

def box19941_31_gram479 : Tree 12 := .close 7 0xb47575b475b3b7a174baa1b454b1
private theorem box19941_31_gram479_checked : box19941_31_gram479.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram478_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram479_run (by decide +kernel)

private def box19941_31_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram478_right.bind (run row19941Orientation.signs 7 0xa7b1b7a1b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_31_gram480_run0 : Option (Grid 12) := box19941_31_gram480_run0Rows.map Grid.ofRows
private theorem box19941_31_gram480_run0_eq : (box19941_31_gram478_right.bind (run row19941Orientation.signs 7 0xa7b1b7a1b74174ba71baa1b4b731)) = box19941_31_gram480_run0 := by decide +kernel

private theorem box19941_31_gram480_run : box19941_31_gram478_right.bind (run row19941Orientation.signs 7 0xa7b1b7a1b74174ba71baa1b4b731) = box19941_31_gram480_run0 :=
  box19941_31_gram480_run0_eq

def box19941_31_gram480 : Tree 12 := .close 7 0xa7b1b7a1b74174ba71baa1b4b731
private theorem box19941_31_gram480_checked : box19941_31_gram480.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram478_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram480_run (by decide +kernel)

def box19941_31_gram478 : Tree 12 := .split 0 0x0 1 11 (64039745413261) box19941_31_gram479 box19941_31_gram480
private theorem box19941_31_gram478_checked : box19941_31_gram478.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram477_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram478_run box19941_31_gram478_left_eq box19941_31_gram478_right_eq box19941_31_gram479_checked box19941_31_gram480_checked

private def box19941_31_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram477_right.bind (run row19941Orientation.signs 2 0x74baa1b4))).map Grid.toRows)
private def box19941_31_gram481_run0 : Option (Grid 12) := box19941_31_gram481_run0Rows.map Grid.ofRows
private theorem box19941_31_gram481_run0_eq : (box19941_31_gram477_right.bind (run row19941Orientation.signs 2 0x74baa1b4)) = box19941_31_gram481_run0 := by decide +kernel

private theorem box19941_31_gram481_run : box19941_31_gram477_right.bind (run row19941Orientation.signs 2 0x74baa1b4) = box19941_31_gram481_run0 :=
  box19941_31_gram481_run0_eq

private def box19941_31_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram481_run0 0 0 1 11 (64039745413261) false).map Grid.toRows)
private def box19941_31_gram481_left : Option (Grid 12) := box19941_31_gram481_leftRows.map Grid.ofRows
private theorem box19941_31_gram481_left_eq : splitChild? row19941Orientation.signs box19941_31_gram481_run0 0 0 1 11 (64039745413261) false = box19941_31_gram481_left := by decide +kernel

private def box19941_31_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram481_run0 0 0 1 11 (64039745413261) true).map Grid.toRows)
private def box19941_31_gram481_right : Option (Grid 12) := box19941_31_gram481_rightRows.map Grid.ofRows
private theorem box19941_31_gram481_right_eq : splitChild? row19941Orientation.signs box19941_31_gram481_run0 0 0 1 11 (64039745413261) true = box19941_31_gram481_right := by decide +kernel

private def box19941_31_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram481_left.bind (run row19941Orientation.signs 6 0xb47575b475a474b154b1b7a1))).map Grid.toRows)
private def box19941_31_gram482_run0 : Option (Grid 12) := box19941_31_gram482_run0Rows.map Grid.ofRows
private theorem box19941_31_gram482_run0_eq : (box19941_31_gram481_left.bind (run row19941Orientation.signs 6 0xb47575b475a474b154b1b7a1)) = box19941_31_gram482_run0 := by decide +kernel

private theorem box19941_31_gram482_run : box19941_31_gram481_left.bind (run row19941Orientation.signs 6 0xb47575b475a474b154b1b7a1) = box19941_31_gram482_run0 :=
  box19941_31_gram482_run0_eq

def box19941_31_gram482 : Tree 12 := .close 6 0xb47575b475a474b154b1b7a1
private theorem box19941_31_gram482_checked : box19941_31_gram482.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram481_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram482_run (by decide +kernel)

private def box19941_31_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram481_right.bind (run row19941Orientation.signs 3 0xa7b1b7a1b741))).map Grid.toRows)
private def box19941_31_gram483_run0 : Option (Grid 12) := box19941_31_gram483_run0Rows.map Grid.ofRows
private theorem box19941_31_gram483_run0_eq : (box19941_31_gram481_right.bind (run row19941Orientation.signs 3 0xa7b1b7a1b741)) = box19941_31_gram483_run0 := by decide +kernel

private theorem box19941_31_gram483_run : box19941_31_gram481_right.bind (run row19941Orientation.signs 3 0xa7b1b7a1b741) = box19941_31_gram483_run0 :=
  box19941_31_gram483_run0_eq

def box19941_31_gram483 : Tree 12 := .close 3 0xa7b1b7a1b741
private theorem box19941_31_gram483_checked : box19941_31_gram483.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram481_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram483_run (by decide +kernel)

def box19941_31_gram481 : Tree 12 := .split 2 0x74baa1b4 1 11 (64039745413261) box19941_31_gram482 box19941_31_gram483
private theorem box19941_31_gram481_checked : box19941_31_gram481.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram477_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram481_run box19941_31_gram481_left_eq box19941_31_gram481_right_eq box19941_31_gram482_checked box19941_31_gram483_checked

def box19941_31_gram477 : Tree 12 := .split 1 0xb731 4 11 (142471575078895) box19941_31_gram478 box19941_31_gram481
private theorem box19941_31_gram477_checked : box19941_31_gram477.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram476_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram477_run box19941_31_gram477_left_eq box19941_31_gram477_right_eq box19941_31_gram478_checked box19941_31_gram481_checked

private def box19941_31_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram476_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1))).map Grid.toRows)
private def box19941_31_gram484_run0 : Option (Grid 12) := box19941_31_gram484_run0Rows.map Grid.ofRows
private theorem box19941_31_gram484_run0_eq : (box19941_31_gram476_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1)) = box19941_31_gram484_run0 := by decide +kernel

private theorem box19941_31_gram484_run : box19941_31_gram476_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1) = box19941_31_gram484_run0 :=
  box19941_31_gram484_run0_eq

def box19941_31_gram484 : Tree 12 := .close 5 0xb051b0315031b08353b1
private theorem box19941_31_gram484_checked : box19941_31_gram484.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram476_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram484_run (by decide +kernel)

def box19941_31_gram476 : Tree 12 := .split 0 0x0 3 11 (-97653386698534) box19941_31_gram477 box19941_31_gram484
private theorem box19941_31_gram476_checked : box19941_31_gram476.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram468_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram476_run box19941_31_gram476_left_eq box19941_31_gram476_right_eq box19941_31_gram477_checked box19941_31_gram484_checked

def box19941_31_gram468 : Tree 12 := .split 0 0x0 1 11 (52835198318171) box19941_31_gram469 box19941_31_gram476
private theorem box19941_31_gram468_checked : box19941_31_gram468.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram467_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram468_run box19941_31_gram468_left_eq box19941_31_gram468_right_eq box19941_31_gram469_checked box19941_31_gram476_checked

private theorem box19941_31_gram485_run : box19941_31_gram467_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram467_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram467_right

private def box19941_31_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram467_right 0 0 1 11 (97653386698533) false).map Grid.toRows)
private def box19941_31_gram485_left : Option (Grid 12) := box19941_31_gram485_leftRows.map Grid.ofRows
private theorem box19941_31_gram485_left_eq : splitChild? row19941Orientation.signs box19941_31_gram467_right 0 0 1 11 (97653386698533) false = box19941_31_gram485_left := by decide +kernel

private def box19941_31_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram467_right 0 0 1 11 (97653386698533) true).map Grid.toRows)
private def box19941_31_gram485_right : Option (Grid 12) := box19941_31_gram485_rightRows.map Grid.ofRows
private theorem box19941_31_gram485_right_eq : splitChild? row19941Orientation.signs box19941_31_gram467_right 0 0 1 11 (97653386698533) true = box19941_31_gram485_right := by decide +kernel

private def box19941_31_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram485_left.bind (run row19941Orientation.signs 4 0x4251a1b454b1b051))).map Grid.toRows)
private def box19941_31_gram486_run0 : Option (Grid 12) := box19941_31_gram486_run0Rows.map Grid.ofRows
private theorem box19941_31_gram486_run0_eq : (box19941_31_gram485_left.bind (run row19941Orientation.signs 4 0x4251a1b454b1b051)) = box19941_31_gram486_run0 := by decide +kernel

private theorem box19941_31_gram486_run : box19941_31_gram485_left.bind (run row19941Orientation.signs 4 0x4251a1b454b1b051) = box19941_31_gram486_run0 :=
  box19941_31_gram486_run0_eq

private def box19941_31_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram486_run0 0 0 3 11 (-97653386698534) false).map Grid.toRows)
private def box19941_31_gram486_left : Option (Grid 12) := box19941_31_gram486_leftRows.map Grid.ofRows
private theorem box19941_31_gram486_left_eq : splitChild? row19941Orientation.signs box19941_31_gram486_run0 0 0 3 11 (-97653386698534) false = box19941_31_gram486_left := by decide +kernel

private def box19941_31_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram486_run0 0 0 3 11 (-97653386698534) true).map Grid.toRows)
private def box19941_31_gram486_right : Option (Grid 12) := box19941_31_gram486_rightRows.map Grid.ofRows
private theorem box19941_31_gram486_right_eq : splitChild? row19941Orientation.signs box19941_31_gram486_run0 0 0 3 11 (-97653386698534) true = box19941_31_gram486_right := by decide +kernel

private def box19941_31_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram486_left.bind (run row19941Orientation.signs 32 0x907697b575b4b7a4709460949574907495629062605274b164b154b1b491926160514051b941b7419731503150212130321071ba61b9b6a7b194a674927491742153536261526532756164b963b993b8b6a764a7a69792766375617597b491b4b974a974b67142717251b741754174ba71bab7a1b74174ba71bab731))).map Grid.toRows)
private def box19941_31_gram487_run0 : Option (Grid 12) := box19941_31_gram487_run0Rows.map Grid.ofRows
private theorem box19941_31_gram487_run0_eq : (box19941_31_gram486_left.bind (run row19941Orientation.signs 32 0x907697b575b4b7a4709460949574907495629062605274b164b154b1b491926160514051b941b7419731503150212130321071ba61b9b6a7b194a674927491742153536261526532756164b963b993b8b6a764a7a69792766375617597b491b4b974a974b67142717251b741754174ba71bab7a1b74174ba71bab731)) = box19941_31_gram487_run0 := by decide +kernel

private def box19941_31_gram487_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram487_run0.bind (run row19941Orientation.signs 30 0x907697b575b4b7a4709460949574907495629062605274b164b154b1b491926160514051b941b7419731503150212130321071ba61b9b6a7b194a674))).map Grid.toRows)
private def box19941_31_gram487_run32 : Option (Grid 12) := box19941_31_gram487_run32Rows.map Grid.ofRows
private theorem box19941_31_gram487_run32_eq : (box19941_31_gram487_run0.bind (run row19941Orientation.signs 30 0x907697b575b4b7a4709460949574907495629062605274b164b154b1b491926160514051b941b7419731503150212130321071ba61b9b6a7b194a674)) = box19941_31_gram487_run32 := by decide +kernel

private theorem box19941_31_gram487_run : box19941_31_gram486_left.bind (run row19941Orientation.signs 62 0x907697b575b4b7a4709460949574907495629062605274b164b154b1b491926160514051b941b7419731503150212130321071ba61b9b6a7b194a674927491742153536261526532756164b963b993b8b6a764a7a69792766375617597b491b4b974a974b67142717251b741754174ba71bab7a1b74174ba71bab731) = box19941_31_gram487_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x907697b575b4b7a4709460949574907495629062605274b164b154b1b491926160514051b941b7419731503150212130321071ba61b9b6a7b194a674927491742153536261526532756164b963b993b8b6a764a7a69792766375617597b491b4b974a974b67142717251b741754174ba71bab7a1b74174ba71bab731 box19941_31_gram487_run0_eq (box19941_31_gram487_run32_eq)

def box19941_31_gram487 : Tree 12 := .close 62 0x907697b575b4b7a4709460949574907495629062605274b164b154b1b491926160514051b941b7419731503150212130321071ba61b9b6a7b194a674927491742153536261526532756164b963b993b8b6a764a7a69792766375617597b491b4b974a974b67142717251b741754174ba71bab7a1b74174ba71bab731
private theorem box19941_31_gram487_checked : box19941_31_gram487.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram486_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram487_run (by decide +kernel)

private def box19941_31_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram486_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_31_gram488_run0 : Option (Grid 12) := box19941_31_gram488_run0Rows.map Grid.ofRows
private theorem box19941_31_gram488_run0_eq : (box19941_31_gram486_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_31_gram488_run0 := by decide +kernel

private theorem box19941_31_gram488_run : box19941_31_gram486_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_31_gram488_run0 :=
  box19941_31_gram488_run0_eq

private def box19941_31_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram488_run0 0 0 4 11 (142471575078895) false).map Grid.toRows)
private def box19941_31_gram488_left : Option (Grid 12) := box19941_31_gram488_leftRows.map Grid.ofRows
private theorem box19941_31_gram488_left_eq : splitChild? row19941Orientation.signs box19941_31_gram488_run0 0 0 4 11 (142471575078895) false = box19941_31_gram488_left := by decide +kernel

private def box19941_31_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram488_run0 0 0 4 11 (142471575078895) true).map Grid.toRows)
private def box19941_31_gram488_right : Option (Grid 12) := box19941_31_gram488_rightRows.map Grid.ofRows
private theorem box19941_31_gram488_right_eq : splitChild? row19941Orientation.signs box19941_31_gram488_run0 0 0 4 11 (142471575078895) true = box19941_31_gram488_right := by decide +kernel

private theorem box19941_31_gram489_run : box19941_31_gram488_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram488_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram488_left

private def box19941_31_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram488_left 0 0 1 11 (86448839603442) false).map Grid.toRows)
private def box19941_31_gram489_left : Option (Grid 12) := box19941_31_gram489_leftRows.map Grid.ofRows
private theorem box19941_31_gram489_left_eq : splitChild? row19941Orientation.signs box19941_31_gram488_left 0 0 1 11 (86448839603442) false = box19941_31_gram489_left := by decide +kernel

private def box19941_31_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram488_left 0 0 1 11 (86448839603442) true).map Grid.toRows)
private def box19941_31_gram489_right : Option (Grid 12) := box19941_31_gram489_rightRows.map Grid.ofRows
private theorem box19941_31_gram489_right_eq : splitChild? row19941Orientation.signs box19941_31_gram488_left 0 0 1 11 (86448839603442) true = box19941_31_gram489_right := by decide +kernel

private def box19941_31_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram489_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_31_gram490_run0 : Option (Grid 12) := box19941_31_gram490_run0Rows.map Grid.ofRows
private theorem box19941_31_gram490_run0_eq : (box19941_31_gram489_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_31_gram490_run0 := by decide +kernel

private theorem box19941_31_gram490_run : box19941_31_gram489_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_31_gram490_run0 :=
  box19941_31_gram490_run0_eq

def box19941_31_gram490 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_31_gram490_checked : box19941_31_gram490.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram489_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram490_run (by decide +kernel)

private def box19941_31_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram489_right.bind (run row19941Orientation.signs 12 0x41baa1b771b4b7a474b1b7a1b74174bab74174baa1b4b731))).map Grid.toRows)
private def box19941_31_gram491_run0 : Option (Grid 12) := box19941_31_gram491_run0Rows.map Grid.ofRows
private theorem box19941_31_gram491_run0_eq : (box19941_31_gram489_right.bind (run row19941Orientation.signs 12 0x41baa1b771b4b7a474b1b7a1b74174bab74174baa1b4b731)) = box19941_31_gram491_run0 := by decide +kernel

private theorem box19941_31_gram491_run : box19941_31_gram489_right.bind (run row19941Orientation.signs 12 0x41baa1b771b4b7a474b1b7a1b74174bab74174baa1b4b731) = box19941_31_gram491_run0 :=
  box19941_31_gram491_run0_eq

def box19941_31_gram491 : Tree 12 := .close 12 0x41baa1b771b4b7a474b1b7a1b74174bab74174baa1b4b731
private theorem box19941_31_gram491_checked : box19941_31_gram491.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram489_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram491_run (by decide +kernel)

def box19941_31_gram489 : Tree 12 := .split 0 0x0 1 11 (86448839603442) box19941_31_gram490 box19941_31_gram491
private theorem box19941_31_gram489_checked : box19941_31_gram489.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram488_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram489_run box19941_31_gram489_left_eq box19941_31_gram489_right_eq box19941_31_gram490_checked box19941_31_gram491_checked

private theorem box19941_31_gram492_run : box19941_31_gram488_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram488_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram488_right

private def box19941_31_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram488_right 0 0 1 11 (86448839603442) false).map Grid.toRows)
private def box19941_31_gram492_left : Option (Grid 12) := box19941_31_gram492_leftRows.map Grid.ofRows
private theorem box19941_31_gram492_left_eq : splitChild? row19941Orientation.signs box19941_31_gram488_right 0 0 1 11 (86448839603442) false = box19941_31_gram492_left := by decide +kernel

private def box19941_31_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram488_right 0 0 1 11 (86448839603442) true).map Grid.toRows)
private def box19941_31_gram492_right : Option (Grid 12) := box19941_31_gram492_rightRows.map Grid.ofRows
private theorem box19941_31_gram492_right_eq : splitChild? row19941Orientation.signs box19941_31_gram488_right 0 0 1 11 (86448839603442) true = box19941_31_gram492_right := by decide +kernel

private def box19941_31_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram492_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_31_gram493_run0 : Option (Grid 12) := box19941_31_gram493_run0Rows.map Grid.ofRows
private theorem box19941_31_gram493_run0_eq : (box19941_31_gram492_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_31_gram493_run0 := by decide +kernel

private theorem box19941_31_gram493_run : box19941_31_gram492_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_31_gram493_run0 :=
  box19941_31_gram493_run0_eq

def box19941_31_gram493 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_31_gram493_checked : box19941_31_gram493.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram492_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram493_run (by decide +kernel)

private def box19941_31_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram492_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731))).map Grid.toRows)
private def box19941_31_gram494_run0 : Option (Grid 12) := box19941_31_gram494_run0Rows.map Grid.ofRows
private theorem box19941_31_gram494_run0_eq : (box19941_31_gram492_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731)) = box19941_31_gram494_run0 := by decide +kernel

private theorem box19941_31_gram494_run : box19941_31_gram492_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731) = box19941_31_gram494_run0 :=
  box19941_31_gram494_run0_eq

def box19941_31_gram494 : Tree 12 := .close 7 0xb7a474b1b7a1b74174baa1b4b731
private theorem box19941_31_gram494_checked : box19941_31_gram494.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram492_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram494_run (by decide +kernel)

def box19941_31_gram492 : Tree 12 := .split 0 0x0 1 11 (86448839603442) box19941_31_gram493 box19941_31_gram494
private theorem box19941_31_gram492_checked : box19941_31_gram492.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram488_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram492_run box19941_31_gram492_left_eq box19941_31_gram492_right_eq box19941_31_gram493_checked box19941_31_gram494_checked

def box19941_31_gram488 : Tree 12 := .split 1 0xb083 4 11 (142471575078895) box19941_31_gram489 box19941_31_gram492
private theorem box19941_31_gram488_checked : box19941_31_gram488.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram486_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram488_run box19941_31_gram488_left_eq box19941_31_gram488_right_eq box19941_31_gram489_checked box19941_31_gram492_checked

def box19941_31_gram486 : Tree 12 := .split 4 0x4251a1b454b1b051 3 11 (-97653386698534) box19941_31_gram487 box19941_31_gram488
private theorem box19941_31_gram486_checked : box19941_31_gram486.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram485_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram486_run box19941_31_gram486_left_eq box19941_31_gram486_right_eq box19941_31_gram487_checked box19941_31_gram488_checked

private def box19941_31_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram485_right.bind (run row19941Orientation.signs 32 0xb162b2919261b2512130321021966152653292b1639161b9b6a7b265a67491746152653264b1b6916391973191746152653293b8b6a764a7639797b4b974a674b74174ba93b8b974b74174ba6571b74174bab74174bab731))).map Grid.toRows)
private def box19941_31_gram495_run0 : Option (Grid 12) := box19941_31_gram495_run0Rows.map Grid.ofRows
private theorem box19941_31_gram495_run0_eq : (box19941_31_gram485_right.bind (run row19941Orientation.signs 32 0xb162b2919261b2512130321021966152653292b1639161b9b6a7b265a67491746152653264b1b6916391973191746152653293b8b6a764a7639797b4b974a674b74174ba93b8b974b74174ba6571b74174bab74174bab731)) = box19941_31_gram495_run0 := by decide +kernel

private def box19941_31_gram495_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram495_run0.bind (run row19941Orientation.signs 12 0xb162b2919261b2512130321021966152653292b1639161b9))).map Grid.toRows)
private def box19941_31_gram495_run32 : Option (Grid 12) := box19941_31_gram495_run32Rows.map Grid.ofRows
private theorem box19941_31_gram495_run32_eq : (box19941_31_gram495_run0.bind (run row19941Orientation.signs 12 0xb162b2919261b2512130321021966152653292b1639161b9)) = box19941_31_gram495_run32 := by decide +kernel

private theorem box19941_31_gram495_run : box19941_31_gram485_right.bind (run row19941Orientation.signs 44 0xb162b2919261b2512130321021966152653292b1639161b9b6a7b265a67491746152653264b1b6916391973191746152653293b8b6a764a7639797b4b974a674b74174ba93b8b974b74174ba6571b74174bab74174bab731) = box19941_31_gram495_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0xb162b2919261b2512130321021966152653292b1639161b9b6a7b265a67491746152653264b1b6916391973191746152653293b8b6a764a7639797b4b974a674b74174ba93b8b974b74174ba6571b74174bab74174bab731 box19941_31_gram495_run0_eq (box19941_31_gram495_run32_eq)

def box19941_31_gram495 : Tree 12 := .close 44 0xb162b2919261b2512130321021966152653292b1639161b9b6a7b265a67491746152653264b1b6916391973191746152653293b8b6a764a7639797b4b974a674b74174ba93b8b974b74174ba6571b74174bab74174bab731
private theorem box19941_31_gram495_checked : box19941_31_gram495.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram485_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram495_run (by decide +kernel)

def box19941_31_gram485 : Tree 12 := .split 0 0x0 1 11 (97653386698533) box19941_31_gram486 box19941_31_gram495
private theorem box19941_31_gram485_checked : box19941_31_gram485.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram467_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram485_run box19941_31_gram485_left_eq box19941_31_gram485_right_eq box19941_31_gram486_checked box19941_31_gram495_checked

def box19941_31_gram467 : Tree 12 := .split 0 0x0 1 11 (75244292508352) box19941_31_gram468 box19941_31_gram485
private theorem box19941_31_gram467_checked : box19941_31_gram467.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram466_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram467_run box19941_31_gram467_left_eq box19941_31_gram467_right_eq box19941_31_gram468_checked box19941_31_gram485_checked

private def box19941_31_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram466_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_31_gram496_run0 : Option (Grid 12) := box19941_31_gram496_run0Rows.map Grid.ofRows
private theorem box19941_31_gram496_run0_eq : (box19941_31_gram466_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_31_gram496_run0 := by decide +kernel

private theorem box19941_31_gram496_run : box19941_31_gram466_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_31_gram496_run0 :=
  box19941_31_gram496_run0_eq

def box19941_31_gram496 : Tree 12 := .close 1 0xb084
private theorem box19941_31_gram496_checked : box19941_31_gram496.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram466_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram496_run (by decide +kernel)

def box19941_31_gram466 : Tree 12 := .split 0 0x0 4 11 (164880669269076) box19941_31_gram467 box19941_31_gram496
private theorem box19941_31_gram466_checked : box19941_31_gram466.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram465_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram466_run box19941_31_gram466_left_eq box19941_31_gram466_right_eq box19941_31_gram467_checked box19941_31_gram496_checked

private def box19941_31_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram465_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_31_gram497_run0 : Option (Grid 12) := box19941_31_gram497_run0Rows.map Grid.ofRows
private theorem box19941_31_gram497_run0_eq : (box19941_31_gram465_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_31_gram497_run0 := by decide +kernel

private theorem box19941_31_gram497_run : box19941_31_gram465_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_31_gram497_run0 :=
  box19941_31_gram497_run0_eq

private def box19941_31_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram497_run0 0 0 4 11 (164880669269076) false).map Grid.toRows)
private def box19941_31_gram497_left : Option (Grid 12) := box19941_31_gram497_leftRows.map Grid.ofRows
private theorem box19941_31_gram497_left_eq : splitChild? row19941Orientation.signs box19941_31_gram497_run0 0 0 4 11 (164880669269076) false = box19941_31_gram497_left := by decide +kernel

private def box19941_31_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram497_run0 0 0 4 11 (164880669269076) true).map Grid.toRows)
private def box19941_31_gram497_right : Option (Grid 12) := box19941_31_gram497_rightRows.map Grid.ofRows
private theorem box19941_31_gram497_right_eq : splitChild? row19941Orientation.signs box19941_31_gram497_run0 0 0 4 11 (164880669269076) true = box19941_31_gram497_right := by decide +kernel

private theorem box19941_31_gram498_run : box19941_31_gram497_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram497_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram497_left

private def box19941_31_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram497_left 0 0 1 11 (75244292508352) false).map Grid.toRows)
private def box19941_31_gram498_left : Option (Grid 12) := box19941_31_gram498_leftRows.map Grid.ofRows
private theorem box19941_31_gram498_left_eq : splitChild? row19941Orientation.signs box19941_31_gram497_left 0 0 1 11 (75244292508352) false = box19941_31_gram498_left := by decide +kernel

private def box19941_31_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram497_left 0 0 1 11 (75244292508352) true).map Grid.toRows)
private def box19941_31_gram498_right : Option (Grid 12) := box19941_31_gram498_rightRows.map Grid.ofRows
private theorem box19941_31_gram498_right_eq : splitChild? row19941Orientation.signs box19941_31_gram497_left 0 0 1 11 (75244292508352) true = box19941_31_gram498_right := by decide +kernel

private def box19941_31_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram498_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031))).map Grid.toRows)
private def box19941_31_gram499_run0 : Option (Grid 12) := box19941_31_gram499_run0Rows.map Grid.ofRows
private theorem box19941_31_gram499_run0_eq : (box19941_31_gram498_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031)) = box19941_31_gram499_run0 := by decide +kernel

private theorem box19941_31_gram499_run : box19941_31_gram498_left.bind (run row19941Orientation.signs 4 0x10b3b052b231b031) = box19941_31_gram499_run0 :=
  box19941_31_gram499_run0_eq

def box19941_31_gram499 : Tree 12 := .close 4 0x10b3b052b231b031
private theorem box19941_31_gram499_checked : box19941_31_gram499.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram498_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram499_run (by decide +kernel)

private def box19941_31_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram498_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_31_gram500_run0 : Option (Grid 12) := box19941_31_gram500_run0Rows.map Grid.ofRows
private theorem box19941_31_gram500_run0_eq : (box19941_31_gram498_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_31_gram500_run0 := by decide +kernel

private theorem box19941_31_gram500_run : box19941_31_gram498_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_31_gram500_run0 :=
  box19941_31_gram500_run0_eq

private def box19941_31_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram500_run0 0 0 3 11 (-52835198318172) false).map Grid.toRows)
private def box19941_31_gram500_left : Option (Grid 12) := box19941_31_gram500_leftRows.map Grid.ofRows
private theorem box19941_31_gram500_left_eq : splitChild? row19941Orientation.signs box19941_31_gram500_run0 0 0 3 11 (-52835198318172) false = box19941_31_gram500_left := by decide +kernel

private def box19941_31_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram500_run0 0 0 3 11 (-52835198318172) true).map Grid.toRows)
private def box19941_31_gram500_right : Option (Grid 12) := box19941_31_gram500_rightRows.map Grid.ofRows
private theorem box19941_31_gram500_right_eq : splitChild? row19941Orientation.signs box19941_31_gram500_run0 0 0 3 11 (-52835198318172) true = box19941_31_gram500_right := by decide +kernel

private theorem box19941_31_gram501_run : box19941_31_gram500_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram500_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram500_left

private def box19941_31_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram500_left 0 0 1 11 (97653386698533) false).map Grid.toRows)
private def box19941_31_gram501_left : Option (Grid 12) := box19941_31_gram501_leftRows.map Grid.ofRows
private theorem box19941_31_gram501_left_eq : splitChild? row19941Orientation.signs box19941_31_gram500_left 0 0 1 11 (97653386698533) false = box19941_31_gram501_left := by decide +kernel

private def box19941_31_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram500_left 0 0 1 11 (97653386698533) true).map Grid.toRows)
private def box19941_31_gram501_right : Option (Grid 12) := box19941_31_gram501_rightRows.map Grid.ofRows
private theorem box19941_31_gram501_right_eq : splitChild? row19941Orientation.signs box19941_31_gram500_left 0 0 1 11 (97653386698533) true = box19941_31_gram501_right := by decide +kernel

private def box19941_31_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram501_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_31_gram502_run0 : Option (Grid 12) := box19941_31_gram502_run0Rows.map Grid.ofRows
private theorem box19941_31_gram502_run0_eq : (box19941_31_gram501_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_31_gram502_run0 := by decide +kernel

private theorem box19941_31_gram502_run : box19941_31_gram501_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_31_gram502_run0 :=
  box19941_31_gram502_run0_eq

def box19941_31_gram502 : Tree 12 := .close 1 0xb031
private theorem box19941_31_gram502_checked : box19941_31_gram502.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram501_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram502_run (by decide +kernel)

private def box19941_31_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram501_right.bind (run row19941Orientation.signs 20 0xb362b632b671b231b721723021306320321021b5b683b2535362653221306320321021b5b253b251))).map Grid.toRows)
private def box19941_31_gram503_run0 : Option (Grid 12) := box19941_31_gram503_run0Rows.map Grid.ofRows
private theorem box19941_31_gram503_run0_eq : (box19941_31_gram501_right.bind (run row19941Orientation.signs 20 0xb362b632b671b231b721723021306320321021b5b683b2535362653221306320321021b5b253b251)) = box19941_31_gram503_run0 := by decide +kernel

private theorem box19941_31_gram503_run : box19941_31_gram501_right.bind (run row19941Orientation.signs 20 0xb362b632b671b231b721723021306320321021b5b683b2535362653221306320321021b5b253b251) = box19941_31_gram503_run0 :=
  box19941_31_gram503_run0_eq

def box19941_31_gram503 : Tree 12 := .close 20 0xb362b632b671b231b721723021306320321021b5b683b2535362653221306320321021b5b253b251
private theorem box19941_31_gram503_checked : box19941_31_gram503.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram501_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram503_run (by decide +kernel)

def box19941_31_gram501 : Tree 12 := .split 0 0x0 1 11 (97653386698533) box19941_31_gram502 box19941_31_gram503
private theorem box19941_31_gram501_checked : box19941_31_gram501.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram500_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram501_run box19941_31_gram501_left_eq box19941_31_gram501_right_eq box19941_31_gram502_checked box19941_31_gram503_checked

private def box19941_31_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram500_right.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_31_gram504_run0 : Option (Grid 12) := box19941_31_gram504_run0Rows.map Grid.ofRows
private theorem box19941_31_gram504_run0_eq : (box19941_31_gram500_right.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_31_gram504_run0 := by decide +kernel

private theorem box19941_31_gram504_run : box19941_31_gram500_right.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_31_gram504_run0 :=
  box19941_31_gram504_run0_eq

def box19941_31_gram504 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_31_gram504_checked : box19941_31_gram504.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram500_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram504_run (by decide +kernel)

def box19941_31_gram500 : Tree 12 := .split 1 0xb051 3 11 (-52835198318172) box19941_31_gram501 box19941_31_gram504
private theorem box19941_31_gram500_checked : box19941_31_gram500.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram498_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram500_run box19941_31_gram500_left_eq box19941_31_gram500_right_eq box19941_31_gram501_checked box19941_31_gram504_checked

def box19941_31_gram498 : Tree 12 := .split 0 0x0 1 11 (75244292508352) box19941_31_gram499 box19941_31_gram500
private theorem box19941_31_gram498_checked : box19941_31_gram498.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram497_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram498_run box19941_31_gram498_left_eq box19941_31_gram498_right_eq box19941_31_gram499_checked box19941_31_gram500_checked

private def box19941_31_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram497_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_31_gram505_run0 : Option (Grid 12) := box19941_31_gram505_run0Rows.map Grid.ofRows
private theorem box19941_31_gram505_run0_eq : (box19941_31_gram497_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_31_gram505_run0 := by decide +kernel

private theorem box19941_31_gram505_run : box19941_31_gram497_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_31_gram505_run0 :=
  box19941_31_gram505_run0_eq

def box19941_31_gram505 : Tree 12 := .close 1 0xb084
private theorem box19941_31_gram505_checked : box19941_31_gram505.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram497_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram505_run (by decide +kernel)

def box19941_31_gram497 : Tree 12 := .split 1 0xb083 4 11 (164880669269076) box19941_31_gram498 box19941_31_gram505
private theorem box19941_31_gram497_checked : box19941_31_gram497.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram465_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram497_run box19941_31_gram497_left_eq box19941_31_gram497_right_eq box19941_31_gram498_checked box19941_31_gram505_checked

def box19941_31_gram465 : Tree 12 := .split 0 0x0 3 11 (-75244292508353) box19941_31_gram466 box19941_31_gram497
theorem box19941_31_gram465_checked : box19941_31_gram465.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram211_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram465_run box19941_31_gram465_left_eq box19941_31_gram465_right_eq box19941_31_gram466_checked box19941_31_gram497_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
