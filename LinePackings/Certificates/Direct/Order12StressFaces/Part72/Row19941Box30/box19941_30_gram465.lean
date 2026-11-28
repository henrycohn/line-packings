module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_30_gram465_run : box19941_30_gram215_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram215_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram215_right

private def box19941_30_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram215_right 0 0 1 11 (74785813889194) false).map Grid.toRows)
private def box19941_30_gram465_left : Option (Grid 12) := box19941_30_gram465_leftRows.map Grid.ofRows
private theorem box19941_30_gram465_left_eq : splitChild? row19941Orientation.signs box19941_30_gram215_right 0 0 1 11 (74785813889194) false = box19941_30_gram465_left := by decide +kernel

private def box19941_30_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram215_right 0 0 1 11 (74785813889194) true).map Grid.toRows)
private def box19941_30_gram465_right : Option (Grid 12) := box19941_30_gram465_rightRows.map Grid.ofRows
private theorem box19941_30_gram465_right_eq : splitChild? row19941Orientation.signs box19941_30_gram215_right 0 0 1 11 (74785813889194) true = box19941_30_gram465_right := by decide +kernel

private theorem box19941_30_gram466_run : box19941_30_gram465_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram465_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram465_left

private def box19941_30_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram465_left 0 0 3 11 (-74785813889195) false).map Grid.toRows)
private def box19941_30_gram466_left : Option (Grid 12) := box19941_30_gram466_leftRows.map Grid.ofRows
private theorem box19941_30_gram466_left_eq : splitChild? row19941Orientation.signs box19941_30_gram465_left 0 0 3 11 (-74785813889195) false = box19941_30_gram466_left := by decide +kernel

private def box19941_30_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram465_left 0 0 3 11 (-74785813889195) true).map Grid.toRows)
private def box19941_30_gram466_right : Option (Grid 12) := box19941_30_gram466_rightRows.map Grid.ofRows
private theorem box19941_30_gram466_right_eq : splitChild? row19941Orientation.signs box19941_30_gram465_left 0 0 3 11 (-74785813889195) true = box19941_30_gram466_right := by decide +kernel

private theorem box19941_30_gram467_run : box19941_30_gram466_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram466_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram466_left

private def box19941_30_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram466_left 0 0 4 11 (164604697760379) false).map Grid.toRows)
private def box19941_30_gram467_left : Option (Grid 12) := box19941_30_gram467_leftRows.map Grid.ofRows
private theorem box19941_30_gram467_left_eq : splitChild? row19941Orientation.signs box19941_30_gram466_left 0 0 4 11 (164604697760379) false = box19941_30_gram467_left := by decide +kernel

private def box19941_30_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram466_left 0 0 4 11 (164604697760379) true).map Grid.toRows)
private def box19941_30_gram467_right : Option (Grid 12) := box19941_30_gram467_rightRows.map Grid.ofRows
private theorem box19941_30_gram467_right_eq : splitChild? row19941Orientation.signs box19941_30_gram466_left 0 0 4 11 (164604697760379) true = box19941_30_gram467_right := by decide +kernel

private theorem box19941_30_gram468_run : box19941_30_gram467_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram467_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram467_left

private def box19941_30_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram467_left 0 0 1 11 (52331092921398) false).map Grid.toRows)
private def box19941_30_gram468_left : Option (Grid 12) := box19941_30_gram468_leftRows.map Grid.ofRows
private theorem box19941_30_gram468_left_eq : splitChild? row19941Orientation.signs box19941_30_gram467_left 0 0 1 11 (52331092921398) false = box19941_30_gram468_left := by decide +kernel

private def box19941_30_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram467_left 0 0 1 11 (52331092921398) true).map Grid.toRows)
private def box19941_30_gram468_right : Option (Grid 12) := box19941_30_gram468_rightRows.map Grid.ofRows
private theorem box19941_30_gram468_right_eq : splitChild? row19941Orientation.signs box19941_30_gram467_left 0 0 1 11 (52331092921398) true = box19941_30_gram468_right := by decide +kernel

private def box19941_30_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram468_left.bind (run row19941Orientation.signs 10 0x65206320b2106052504140b1b031b05254b1b251))).map Grid.toRows)
private def box19941_30_gram469_run0 : Option (Grid 12) := box19941_30_gram469_run0Rows.map Grid.ofRows
private theorem box19941_30_gram469_run0_eq : (box19941_30_gram468_left.bind (run row19941Orientation.signs 10 0x65206320b2106052504140b1b031b05254b1b251)) = box19941_30_gram469_run0 := by decide +kernel

private theorem box19941_30_gram469_run : box19941_30_gram468_left.bind (run row19941Orientation.signs 10 0x65206320b2106052504140b1b031b05254b1b251) = box19941_30_gram469_run0 :=
  box19941_30_gram469_run0_eq

private def box19941_30_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram469_run0 0 0 3 11 (-97240534856991) false).map Grid.toRows)
private def box19941_30_gram469_left : Option (Grid 12) := box19941_30_gram469_leftRows.map Grid.ofRows
private theorem box19941_30_gram469_left_eq : splitChild? row19941Orientation.signs box19941_30_gram469_run0 0 0 3 11 (-97240534856991) false = box19941_30_gram469_left := by decide +kernel

private def box19941_30_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram469_run0 0 0 3 11 (-97240534856991) true).map Grid.toRows)
private def box19941_30_gram469_right : Option (Grid 12) := box19941_30_gram469_rightRows.map Grid.ofRows
private theorem box19941_30_gram469_right_eq : splitChild? row19941Orientation.signs box19941_30_gram469_run0 0 0 3 11 (-97240534856991) true = box19941_30_gram469_right := by decide +kernel

private theorem box19941_30_gram470_run : box19941_30_gram469_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram469_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram469_left

private def box19941_30_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram469_left 0 0 4 11 (142149976792583) false).map Grid.toRows)
private def box19941_30_gram470_left : Option (Grid 12) := box19941_30_gram470_leftRows.map Grid.ofRows
private theorem box19941_30_gram470_left_eq : splitChild? row19941Orientation.signs box19941_30_gram469_left 0 0 4 11 (142149976792583) false = box19941_30_gram470_left := by decide +kernel

private def box19941_30_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram469_left 0 0 4 11 (142149976792583) true).map Grid.toRows)
private def box19941_30_gram470_right : Option (Grid 12) := box19941_30_gram470_rightRows.map Grid.ofRows
private theorem box19941_30_gram470_right_eq : splitChild? row19941Orientation.signs box19941_30_gram469_left 0 0 4 11 (142149976792583) true = box19941_30_gram470_right := by decide +kernel

private def box19941_30_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram470_left.bind (run row19941Orientation.signs 5 0x43b774b575b3b7a1a1b4))).map Grid.toRows)
private def box19941_30_gram471_run0 : Option (Grid 12) := box19941_30_gram471_run0Rows.map Grid.ofRows
private theorem box19941_30_gram471_run0_eq : (box19941_30_gram470_left.bind (run row19941Orientation.signs 5 0x43b774b575b3b7a1a1b4)) = box19941_30_gram471_run0 := by decide +kernel

private theorem box19941_30_gram471_run : box19941_30_gram470_left.bind (run row19941Orientation.signs 5 0x43b774b575b3b7a1a1b4) = box19941_30_gram471_run0 :=
  box19941_30_gram471_run0_eq

private def box19941_30_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram471_run0 0 0 1 11 (41103732437500) false).map Grid.toRows)
private def box19941_30_gram471_left : Option (Grid 12) := box19941_30_gram471_leftRows.map Grid.ofRows
private theorem box19941_30_gram471_left_eq : splitChild? row19941Orientation.signs box19941_30_gram471_run0 0 0 1 11 (41103732437500) false = box19941_30_gram471_left := by decide +kernel

private def box19941_30_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram471_run0 0 0 1 11 (41103732437500) true).map Grid.toRows)
private def box19941_30_gram471_right : Option (Grid 12) := box19941_30_gram471_rightRows.map Grid.ofRows
private theorem box19941_30_gram471_right_eq : splitChild? row19941Orientation.signs box19941_30_gram471_run0 0 0 1 11 (41103732437500) true = box19941_30_gram471_right := by decide +kernel

private def box19941_30_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram471_left.bind (run row19941Orientation.signs 7 0xb45353626532324042b554b143b1))).map Grid.toRows)
private def box19941_30_gram472_run0 : Option (Grid 12) := box19941_30_gram472_run0Rows.map Grid.ofRows
private theorem box19941_30_gram472_run0_eq : (box19941_30_gram471_left.bind (run row19941Orientation.signs 7 0xb45353626532324042b554b143b1)) = box19941_30_gram472_run0 := by decide +kernel

private theorem box19941_30_gram472_run : box19941_30_gram471_left.bind (run row19941Orientation.signs 7 0xb45353626532324042b554b143b1) = box19941_30_gram472_run0 :=
  box19941_30_gram472_run0_eq

def box19941_30_gram472 : Tree 12 := .close 7 0xb45353626532324042b554b143b1
private theorem box19941_30_gram472_checked : box19941_30_gram472.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram471_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram472_run (by decide +kernel)

private def box19941_30_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram471_right.bind (run row19941Orientation.signs 11 0xb47074ba70b3b073b730b31070b1b7a1b051b731b031))).map Grid.toRows)
private def box19941_30_gram473_run0 : Option (Grid 12) := box19941_30_gram473_run0Rows.map Grid.ofRows
private theorem box19941_30_gram473_run0_eq : (box19941_30_gram471_right.bind (run row19941Orientation.signs 11 0xb47074ba70b3b073b730b31070b1b7a1b051b731b031)) = box19941_30_gram473_run0 := by decide +kernel

private theorem box19941_30_gram473_run : box19941_30_gram471_right.bind (run row19941Orientation.signs 11 0xb47074ba70b3b073b730b31070b1b7a1b051b731b031) = box19941_30_gram473_run0 :=
  box19941_30_gram473_run0_eq

def box19941_30_gram473 : Tree 12 := .close 11 0xb47074ba70b3b073b730b31070b1b7a1b051b731b031
private theorem box19941_30_gram473_checked : box19941_30_gram473.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram471_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram473_run (by decide +kernel)

def box19941_30_gram471 : Tree 12 := .split 5 0x43b774b575b3b7a1a1b4 1 11 (41103732437500) box19941_30_gram472 box19941_30_gram473
private theorem box19941_30_gram471_checked : box19941_30_gram471.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram470_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram471_run box19941_30_gram471_left_eq box19941_30_gram471_right_eq box19941_30_gram472_checked box19941_30_gram473_checked

private def box19941_30_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram470_right.bind (run row19941Orientation.signs 12 0x43b554b3b4535362653243b13240431042b554b140b143b0))).map Grid.toRows)
private def box19941_30_gram474_run0 : Option (Grid 12) := box19941_30_gram474_run0Rows.map Grid.ofRows
private theorem box19941_30_gram474_run0_eq : (box19941_30_gram470_right.bind (run row19941Orientation.signs 12 0x43b554b3b4535362653243b13240431042b554b140b143b0)) = box19941_30_gram474_run0 := by decide +kernel

private theorem box19941_30_gram474_run : box19941_30_gram470_right.bind (run row19941Orientation.signs 12 0x43b554b3b4535362653243b13240431042b554b140b143b0) = box19941_30_gram474_run0 :=
  box19941_30_gram474_run0_eq

def box19941_30_gram474 : Tree 12 := .close 12 0x43b554b3b4535362653243b13240431042b554b140b143b0
private theorem box19941_30_gram474_checked : box19941_30_gram474.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram470_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram474_run (by decide +kernel)

def box19941_30_gram470 : Tree 12 := .split 0 0x0 4 11 (142149976792583) box19941_30_gram471 box19941_30_gram474
private theorem box19941_30_gram470_checked : box19941_30_gram470.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram469_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram470_run box19941_30_gram470_left_eq box19941_30_gram470_right_eq box19941_30_gram471_checked box19941_30_gram474_checked

private def box19941_30_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram469_right.bind (run row19941Orientation.signs 5 0x52315321213032b5b231))).map Grid.toRows)
private def box19941_30_gram475_run0 : Option (Grid 12) := box19941_30_gram475_run0Rows.map Grid.ofRows
private theorem box19941_30_gram475_run0_eq : (box19941_30_gram469_right.bind (run row19941Orientation.signs 5 0x52315321213032b5b231)) = box19941_30_gram475_run0 := by decide +kernel

private theorem box19941_30_gram475_run : box19941_30_gram469_right.bind (run row19941Orientation.signs 5 0x52315321213032b5b231) = box19941_30_gram475_run0 :=
  box19941_30_gram475_run0_eq

def box19941_30_gram475 : Tree 12 := .close 5 0x52315321213032b5b231
private theorem box19941_30_gram475_checked : box19941_30_gram475.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram469_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram475_run (by decide +kernel)

def box19941_30_gram469 : Tree 12 := .split 10 0x65206320b2106052504140b1b031b05254b1b251 3 11 (-97240534856991) box19941_30_gram470 box19941_30_gram475
private theorem box19941_30_gram469_checked : box19941_30_gram469.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram468_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram469_run box19941_30_gram469_left_eq box19941_30_gram469_right_eq box19941_30_gram470_checked box19941_30_gram475_checked

private theorem box19941_30_gram476_run : box19941_30_gram468_right.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram468_right :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram468_right

private def box19941_30_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram468_right 0 0 3 11 (-97240534856991) false).map Grid.toRows)
private def box19941_30_gram476_left : Option (Grid 12) := box19941_30_gram476_leftRows.map Grid.ofRows
private theorem box19941_30_gram476_left_eq : splitChild? row19941Orientation.signs box19941_30_gram468_right 0 0 3 11 (-97240534856991) false = box19941_30_gram476_left := by decide +kernel

private def box19941_30_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram468_right 0 0 3 11 (-97240534856991) true).map Grid.toRows)
private def box19941_30_gram476_right : Option (Grid 12) := box19941_30_gram476_rightRows.map Grid.ofRows
private theorem box19941_30_gram476_right_eq : splitChild? row19941Orientation.signs box19941_30_gram468_right 0 0 3 11 (-97240534856991) true = box19941_30_gram476_right := by decide +kernel

private def box19941_30_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram476_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_30_gram477_run0 : Option (Grid 12) := box19941_30_gram477_run0Rows.map Grid.ofRows
private theorem box19941_30_gram477_run0_eq : (box19941_30_gram476_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_30_gram477_run0 := by decide +kernel

private theorem box19941_30_gram477_run : box19941_30_gram476_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_30_gram477_run0 :=
  box19941_30_gram477_run0_eq

private def box19941_30_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram477_run0 0 0 4 11 (142149976792583) false).map Grid.toRows)
private def box19941_30_gram477_left : Option (Grid 12) := box19941_30_gram477_leftRows.map Grid.ofRows
private theorem box19941_30_gram477_left_eq : splitChild? row19941Orientation.signs box19941_30_gram477_run0 0 0 4 11 (142149976792583) false = box19941_30_gram477_left := by decide +kernel

private def box19941_30_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram477_run0 0 0 4 11 (142149976792583) true).map Grid.toRows)
private def box19941_30_gram477_right : Option (Grid 12) := box19941_30_gram477_rightRows.map Grid.ofRows
private theorem box19941_30_gram477_right_eq : splitChild? row19941Orientation.signs box19941_30_gram477_run0 0 0 4 11 (142149976792583) true = box19941_30_gram477_right := by decide +kernel

private theorem box19941_30_gram478_run : box19941_30_gram477_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram477_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram477_left

private def box19941_30_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram477_left 0 0 1 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram478_left : Option (Grid 12) := box19941_30_gram478_leftRows.map Grid.ofRows
private theorem box19941_30_gram478_left_eq : splitChild? row19941Orientation.signs box19941_30_gram477_left 0 0 1 11 (63558453405296) false = box19941_30_gram478_left := by decide +kernel

private def box19941_30_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram477_left 0 0 1 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram478_right : Option (Grid 12) := box19941_30_gram478_rightRows.map Grid.ofRows
private theorem box19941_30_gram478_right_eq : splitChild? row19941Orientation.signs box19941_30_gram477_left 0 0 1 11 (63558453405296) true = box19941_30_gram478_right := by decide +kernel

private def box19941_30_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram478_left.bind (run row19941Orientation.signs 8 0xb47575b475a474b1b7a174baa1b454b1))).map Grid.toRows)
private def box19941_30_gram479_run0 : Option (Grid 12) := box19941_30_gram479_run0Rows.map Grid.ofRows
private theorem box19941_30_gram479_run0_eq : (box19941_30_gram478_left.bind (run row19941Orientation.signs 8 0xb47575b475a474b1b7a174baa1b454b1)) = box19941_30_gram479_run0 := by decide +kernel

private theorem box19941_30_gram479_run : box19941_30_gram478_left.bind (run row19941Orientation.signs 8 0xb47575b475a474b1b7a174baa1b454b1) = box19941_30_gram479_run0 :=
  box19941_30_gram479_run0_eq

def box19941_30_gram479 : Tree 12 := .close 8 0xb47575b475a474b1b7a174baa1b454b1
private theorem box19941_30_gram479_checked : box19941_30_gram479.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram478_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram479_run (by decide +kernel)

private def box19941_30_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram478_right.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174baa1b4b731))).map Grid.toRows)
private def box19941_30_gram480_run0 : Option (Grid 12) := box19941_30_gram480_run0Rows.map Grid.ofRows
private theorem box19941_30_gram480_run0_eq : (box19941_30_gram478_right.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174baa1b4b731)) = box19941_30_gram480_run0 := by decide +kernel

private theorem box19941_30_gram480_run : box19941_30_gram478_right.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174baa1b4b731) = box19941_30_gram480_run0 :=
  box19941_30_gram480_run0_eq

def box19941_30_gram480 : Tree 12 := .close 6 0xa7b1b7a1b74174baa1b4b731
private theorem box19941_30_gram480_checked : box19941_30_gram480.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram478_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram480_run (by decide +kernel)

def box19941_30_gram478 : Tree 12 := .split 0 0x0 1 11 (63558453405296) box19941_30_gram479 box19941_30_gram480
private theorem box19941_30_gram478_checked : box19941_30_gram478.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram477_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram478_run box19941_30_gram478_left_eq box19941_30_gram478_right_eq box19941_30_gram479_checked box19941_30_gram480_checked

private def box19941_30_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram477_right.bind (run row19941Orientation.signs 2 0x74baa1b4))).map Grid.toRows)
private def box19941_30_gram481_run0 : Option (Grid 12) := box19941_30_gram481_run0Rows.map Grid.ofRows
private theorem box19941_30_gram481_run0_eq : (box19941_30_gram477_right.bind (run row19941Orientation.signs 2 0x74baa1b4)) = box19941_30_gram481_run0 := by decide +kernel

private theorem box19941_30_gram481_run : box19941_30_gram477_right.bind (run row19941Orientation.signs 2 0x74baa1b4) = box19941_30_gram481_run0 :=
  box19941_30_gram481_run0_eq

private def box19941_30_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram481_run0 0 0 1 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram481_left : Option (Grid 12) := box19941_30_gram481_leftRows.map Grid.ofRows
private theorem box19941_30_gram481_left_eq : splitChild? row19941Orientation.signs box19941_30_gram481_run0 0 0 1 11 (63558453405296) false = box19941_30_gram481_left := by decide +kernel

private def box19941_30_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram481_run0 0 0 1 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram481_right : Option (Grid 12) := box19941_30_gram481_rightRows.map Grid.ofRows
private theorem box19941_30_gram481_right_eq : splitChild? row19941Orientation.signs box19941_30_gram481_run0 0 0 1 11 (63558453405296) true = box19941_30_gram481_right := by decide +kernel

private def box19941_30_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram481_left.bind (run row19941Orientation.signs 5 0xb47575b475b354b1b7a1))).map Grid.toRows)
private def box19941_30_gram482_run0 : Option (Grid 12) := box19941_30_gram482_run0Rows.map Grid.ofRows
private theorem box19941_30_gram482_run0_eq : (box19941_30_gram481_left.bind (run row19941Orientation.signs 5 0xb47575b475b354b1b7a1)) = box19941_30_gram482_run0 := by decide +kernel

private theorem box19941_30_gram482_run : box19941_30_gram481_left.bind (run row19941Orientation.signs 5 0xb47575b475b354b1b7a1) = box19941_30_gram482_run0 :=
  box19941_30_gram482_run0_eq

def box19941_30_gram482 : Tree 12 := .close 5 0xb47575b475b354b1b7a1
private theorem box19941_30_gram482_checked : box19941_30_gram482.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram481_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram482_run (by decide +kernel)

private def box19941_30_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram481_right.bind (run row19941Orientation.signs 4 0xa7b1b7a1b741b731))).map Grid.toRows)
private def box19941_30_gram483_run0 : Option (Grid 12) := box19941_30_gram483_run0Rows.map Grid.ofRows
private theorem box19941_30_gram483_run0_eq : (box19941_30_gram481_right.bind (run row19941Orientation.signs 4 0xa7b1b7a1b741b731)) = box19941_30_gram483_run0 := by decide +kernel

private theorem box19941_30_gram483_run : box19941_30_gram481_right.bind (run row19941Orientation.signs 4 0xa7b1b7a1b741b731) = box19941_30_gram483_run0 :=
  box19941_30_gram483_run0_eq

def box19941_30_gram483 : Tree 12 := .close 4 0xa7b1b7a1b741b731
private theorem box19941_30_gram483_checked : box19941_30_gram483.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram481_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram483_run (by decide +kernel)

def box19941_30_gram481 : Tree 12 := .split 2 0x74baa1b4 1 11 (63558453405296) box19941_30_gram482 box19941_30_gram483
private theorem box19941_30_gram481_checked : box19941_30_gram481.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram477_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram481_run box19941_30_gram481_left_eq box19941_30_gram481_right_eq box19941_30_gram482_checked box19941_30_gram483_checked

def box19941_30_gram477 : Tree 12 := .split 1 0xb731 4 11 (142149976792583) box19941_30_gram478 box19941_30_gram481
private theorem box19941_30_gram477_checked : box19941_30_gram477.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram476_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram477_run box19941_30_gram477_left_eq box19941_30_gram477_right_eq box19941_30_gram478_checked box19941_30_gram481_checked

private def box19941_30_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram476_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1))).map Grid.toRows)
private def box19941_30_gram484_run0 : Option (Grid 12) := box19941_30_gram484_run0Rows.map Grid.ofRows
private theorem box19941_30_gram484_run0_eq : (box19941_30_gram476_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1)) = box19941_30_gram484_run0 := by decide +kernel

private theorem box19941_30_gram484_run : box19941_30_gram476_right.bind (run row19941Orientation.signs 5 0xb051b0315031b08353b1) = box19941_30_gram484_run0 :=
  box19941_30_gram484_run0_eq

def box19941_30_gram484 : Tree 12 := .close 5 0xb051b0315031b08353b1
private theorem box19941_30_gram484_checked : box19941_30_gram484.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram476_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram484_run (by decide +kernel)

def box19941_30_gram476 : Tree 12 := .split 0 0x0 3 11 (-97240534856991) box19941_30_gram477 box19941_30_gram484
private theorem box19941_30_gram476_checked : box19941_30_gram476.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram468_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram476_run box19941_30_gram476_left_eq box19941_30_gram476_right_eq box19941_30_gram477_checked box19941_30_gram484_checked

def box19941_30_gram468 : Tree 12 := .split 0 0x0 1 11 (52331092921398) box19941_30_gram469 box19941_30_gram476
private theorem box19941_30_gram468_checked : box19941_30_gram468.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram467_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram468_run box19941_30_gram468_left_eq box19941_30_gram468_right_eq box19941_30_gram469_checked box19941_30_gram476_checked

private def box19941_30_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram467_right.bind (run row19941Orientation.signs 4 0x9063934143b891b4))).map Grid.toRows)
private def box19941_30_gram485_run0 : Option (Grid 12) := box19941_30_gram485_run0Rows.map Grid.ofRows
private theorem box19941_30_gram485_run0_eq : (box19941_30_gram467_right.bind (run row19941Orientation.signs 4 0x9063934143b891b4)) = box19941_30_gram485_run0 := by decide +kernel

private theorem box19941_30_gram485_run : box19941_30_gram467_right.bind (run row19941Orientation.signs 4 0x9063934143b891b4) = box19941_30_gram485_run0 :=
  box19941_30_gram485_run0_eq

def box19941_30_gram485 : Tree 12 := .close 4 0x9063934143b891b4
private theorem box19941_30_gram485_checked : box19941_30_gram485.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram467_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram485_run (by decide +kernel)

def box19941_30_gram467 : Tree 12 := .split 0 0x0 4 11 (164604697760379) box19941_30_gram468 box19941_30_gram485
private theorem box19941_30_gram467_checked : box19941_30_gram467.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram466_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram467_run box19941_30_gram467_left_eq box19941_30_gram467_right_eq box19941_30_gram468_checked box19941_30_gram485_checked

private def box19941_30_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram466_right.bind (run row19941Orientation.signs 3 0x52b3b253b231))).map Grid.toRows)
private def box19941_30_gram486_run0 : Option (Grid 12) := box19941_30_gram486_run0Rows.map Grid.ofRows
private theorem box19941_30_gram486_run0_eq : (box19941_30_gram466_right.bind (run row19941Orientation.signs 3 0x52b3b253b231)) = box19941_30_gram486_run0 := by decide +kernel

private theorem box19941_30_gram486_run : box19941_30_gram466_right.bind (run row19941Orientation.signs 3 0x52b3b253b231) = box19941_30_gram486_run0 :=
  box19941_30_gram486_run0_eq

def box19941_30_gram486 : Tree 12 := .close 3 0x52b3b253b231
private theorem box19941_30_gram486_checked : box19941_30_gram486.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram466_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram486_run (by decide +kernel)

def box19941_30_gram466 : Tree 12 := .split 0 0x0 3 11 (-74785813889195) box19941_30_gram467 box19941_30_gram486
private theorem box19941_30_gram466_checked : box19941_30_gram466.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram465_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram466_run box19941_30_gram466_left_eq box19941_30_gram466_right_eq box19941_30_gram467_checked box19941_30_gram486_checked

private def box19941_30_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram465_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_30_gram487_run0 : Option (Grid 12) := box19941_30_gram487_run0Rows.map Grid.ofRows
private theorem box19941_30_gram487_run0_eq : (box19941_30_gram465_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_30_gram487_run0 := by decide +kernel

private theorem box19941_30_gram487_run : box19941_30_gram465_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_30_gram487_run0 :=
  box19941_30_gram487_run0_eq

private def box19941_30_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram487_run0 0 0 3 11 (-74785813889195) false).map Grid.toRows)
private def box19941_30_gram487_left : Option (Grid 12) := box19941_30_gram487_leftRows.map Grid.ofRows
private theorem box19941_30_gram487_left_eq : splitChild? row19941Orientation.signs box19941_30_gram487_run0 0 0 3 11 (-74785813889195) false = box19941_30_gram487_left := by decide +kernel

private def box19941_30_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram487_run0 0 0 3 11 (-74785813889195) true).map Grid.toRows)
private def box19941_30_gram487_right : Option (Grid 12) := box19941_30_gram487_rightRows.map Grid.ofRows
private theorem box19941_30_gram487_right_eq : splitChild? row19941Orientation.signs box19941_30_gram487_run0 0 0 3 11 (-74785813889195) true = box19941_30_gram487_right := by decide +kernel

private theorem box19941_30_gram488_run : box19941_30_gram487_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram487_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram487_left

private def box19941_30_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram487_left 0 0 4 11 (164604697760379) false).map Grid.toRows)
private def box19941_30_gram488_left : Option (Grid 12) := box19941_30_gram488_leftRows.map Grid.ofRows
private theorem box19941_30_gram488_left_eq : splitChild? row19941Orientation.signs box19941_30_gram487_left 0 0 4 11 (164604697760379) false = box19941_30_gram488_left := by decide +kernel

private def box19941_30_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram487_left 0 0 4 11 (164604697760379) true).map Grid.toRows)
private def box19941_30_gram488_right : Option (Grid 12) := box19941_30_gram488_rightRows.map Grid.ofRows
private theorem box19941_30_gram488_right_eq : splitChild? row19941Orientation.signs box19941_30_gram487_left 0 0 4 11 (164604697760379) true = box19941_30_gram488_right := by decide +kernel

private theorem box19941_30_gram489_run : box19941_30_gram488_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram488_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram488_left

private def box19941_30_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram488_left 0 0 1 11 (97240534856990) false).map Grid.toRows)
private def box19941_30_gram489_left : Option (Grid 12) := box19941_30_gram489_leftRows.map Grid.ofRows
private theorem box19941_30_gram489_left_eq : splitChild? row19941Orientation.signs box19941_30_gram488_left 0 0 1 11 (97240534856990) false = box19941_30_gram489_left := by decide +kernel

private def box19941_30_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram488_left 0 0 1 11 (97240534856990) true).map Grid.toRows)
private def box19941_30_gram489_right : Option (Grid 12) := box19941_30_gram489_rightRows.map Grid.ofRows
private theorem box19941_30_gram489_right_eq : splitChild? row19941Orientation.signs box19941_30_gram488_left 0 0 1 11 (97240534856990) true = box19941_30_gram489_right := by decide +kernel

private def box19941_30_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram489_left.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_30_gram490_run0 : Option (Grid 12) := box19941_30_gram490_run0Rows.map Grid.ofRows
private theorem box19941_30_gram490_run0_eq : (box19941_30_gram489_left.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_30_gram490_run0 := by decide +kernel

private theorem box19941_30_gram490_run : box19941_30_gram489_left.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_30_gram490_run0 :=
  box19941_30_gram490_run0_eq

private def box19941_30_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram490_run0 0 0 3 11 (-97240534856991) false).map Grid.toRows)
private def box19941_30_gram490_left : Option (Grid 12) := box19941_30_gram490_leftRows.map Grid.ofRows
private theorem box19941_30_gram490_left_eq : splitChild? row19941Orientation.signs box19941_30_gram490_run0 0 0 3 11 (-97240534856991) false = box19941_30_gram490_left := by decide +kernel

private def box19941_30_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram490_run0 0 0 3 11 (-97240534856991) true).map Grid.toRows)
private def box19941_30_gram490_right : Option (Grid 12) := box19941_30_gram490_rightRows.map Grid.ofRows
private theorem box19941_30_gram490_right_eq : splitChild? row19941Orientation.signs box19941_30_gram490_run0 0 0 3 11 (-97240534856991) true = box19941_30_gram490_right := by decide +kernel

private def box19941_30_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram490_left.bind (run row19941Orientation.signs 10 0xb17474b1b471b74174ba71bab7a1b74174bab731))).map Grid.toRows)
private def box19941_30_gram491_run0 : Option (Grid 12) := box19941_30_gram491_run0Rows.map Grid.ofRows
private theorem box19941_30_gram491_run0_eq : (box19941_30_gram490_left.bind (run row19941Orientation.signs 10 0xb17474b1b471b74174ba71bab7a1b74174bab731)) = box19941_30_gram491_run0 := by decide +kernel

private theorem box19941_30_gram491_run : box19941_30_gram490_left.bind (run row19941Orientation.signs 10 0xb17474b1b471b74174ba71bab7a1b74174bab731) = box19941_30_gram491_run0 :=
  box19941_30_gram491_run0_eq

def box19941_30_gram491 : Tree 12 := .close 10 0xb17474b1b471b74174ba71bab7a1b74174bab731
private theorem box19941_30_gram491_checked : box19941_30_gram491.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram490_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram491_run (by decide +kernel)

private def box19941_30_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram490_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_30_gram492_run0 : Option (Grid 12) := box19941_30_gram492_run0Rows.map Grid.ofRows
private theorem box19941_30_gram492_run0_eq : (box19941_30_gram490_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_30_gram492_run0 := by decide +kernel

private theorem box19941_30_gram492_run : box19941_30_gram490_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_30_gram492_run0 :=
  box19941_30_gram492_run0_eq

private def box19941_30_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram492_run0 0 0 4 11 (142149976792583) false).map Grid.toRows)
private def box19941_30_gram492_left : Option (Grid 12) := box19941_30_gram492_leftRows.map Grid.ofRows
private theorem box19941_30_gram492_left_eq : splitChild? row19941Orientation.signs box19941_30_gram492_run0 0 0 4 11 (142149976792583) false = box19941_30_gram492_left := by decide +kernel

private def box19941_30_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram492_run0 0 0 4 11 (142149976792583) true).map Grid.toRows)
private def box19941_30_gram492_right : Option (Grid 12) := box19941_30_gram492_rightRows.map Grid.ofRows
private theorem box19941_30_gram492_right_eq : splitChild? row19941Orientation.signs box19941_30_gram492_run0 0 0 4 11 (142149976792583) true = box19941_30_gram492_right := by decide +kernel

private theorem box19941_30_gram493_run : box19941_30_gram492_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram492_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram492_left

private def box19941_30_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram492_left 0 0 1 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram493_left : Option (Grid 12) := box19941_30_gram493_leftRows.map Grid.ofRows
private theorem box19941_30_gram493_left_eq : splitChild? row19941Orientation.signs box19941_30_gram492_left 0 0 1 11 (86013174373092) false = box19941_30_gram493_left := by decide +kernel

private def box19941_30_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram492_left 0 0 1 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram493_right : Option (Grid 12) := box19941_30_gram493_rightRows.map Grid.ofRows
private theorem box19941_30_gram493_right_eq : splitChild? row19941Orientation.signs box19941_30_gram492_left 0 0 1 11 (86013174373092) true = box19941_30_gram493_right := by decide +kernel

private def box19941_30_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram493_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_30_gram494_run0 : Option (Grid 12) := box19941_30_gram494_run0Rows.map Grid.ofRows
private theorem box19941_30_gram494_run0_eq : (box19941_30_gram493_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_30_gram494_run0 := by decide +kernel

private theorem box19941_30_gram494_run : box19941_30_gram493_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_30_gram494_run0 :=
  box19941_30_gram494_run0_eq

def box19941_30_gram494 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_30_gram494_checked : box19941_30_gram494.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram493_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram494_run (by decide +kernel)

private def box19941_30_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram493_right.bind (run row19941Orientation.signs 11 0xb1a771b4b7a474b1b7a1b74174bab74174baa1b4b731))).map Grid.toRows)
private def box19941_30_gram495_run0 : Option (Grid 12) := box19941_30_gram495_run0Rows.map Grid.ofRows
private theorem box19941_30_gram495_run0_eq : (box19941_30_gram493_right.bind (run row19941Orientation.signs 11 0xb1a771b4b7a474b1b7a1b74174bab74174baa1b4b731)) = box19941_30_gram495_run0 := by decide +kernel

private theorem box19941_30_gram495_run : box19941_30_gram493_right.bind (run row19941Orientation.signs 11 0xb1a771b4b7a474b1b7a1b74174bab74174baa1b4b731) = box19941_30_gram495_run0 :=
  box19941_30_gram495_run0_eq

def box19941_30_gram495 : Tree 12 := .close 11 0xb1a771b4b7a474b1b7a1b74174bab74174baa1b4b731
private theorem box19941_30_gram495_checked : box19941_30_gram495.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram493_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram495_run (by decide +kernel)

def box19941_30_gram493 : Tree 12 := .split 0 0x0 1 11 (86013174373092) box19941_30_gram494 box19941_30_gram495
private theorem box19941_30_gram493_checked : box19941_30_gram493.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram492_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram493_run box19941_30_gram493_left_eq box19941_30_gram493_right_eq box19941_30_gram494_checked box19941_30_gram495_checked

private def box19941_30_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram492_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_30_gram496_run0 : Option (Grid 12) := box19941_30_gram496_run0Rows.map Grid.ofRows
private theorem box19941_30_gram496_run0_eq : (box19941_30_gram492_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_30_gram496_run0 := by decide +kernel

private theorem box19941_30_gram496_run : box19941_30_gram492_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_30_gram496_run0 :=
  box19941_30_gram496_run0_eq

private def box19941_30_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram496_run0 0 0 1 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram496_left : Option (Grid 12) := box19941_30_gram496_leftRows.map Grid.ofRows
private theorem box19941_30_gram496_left_eq : splitChild? row19941Orientation.signs box19941_30_gram496_run0 0 0 1 11 (86013174373092) false = box19941_30_gram496_left := by decide +kernel

private def box19941_30_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram496_run0 0 0 1 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram496_right : Option (Grid 12) := box19941_30_gram496_rightRows.map Grid.ofRows
private theorem box19941_30_gram496_right_eq : splitChild? row19941Orientation.signs box19941_30_gram496_run0 0 0 1 11 (86013174373092) true = box19941_30_gram496_right := by decide +kernel

private def box19941_30_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram496_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_30_gram497_run0 : Option (Grid 12) := box19941_30_gram497_run0Rows.map Grid.ofRows
private theorem box19941_30_gram497_run0_eq : (box19941_30_gram496_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_30_gram497_run0 := by decide +kernel

private theorem box19941_30_gram497_run : box19941_30_gram496_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_30_gram497_run0 :=
  box19941_30_gram497_run0_eq

def box19941_30_gram497 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_30_gram497_checked : box19941_30_gram497.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram496_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram497_run (by decide +kernel)

private def box19941_30_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram496_right.bind (run row19941Orientation.signs 11 0x75a474b1b7a175a1b741754174baa1b4a5b154b1b731))).map Grid.toRows)
private def box19941_30_gram498_run0 : Option (Grid 12) := box19941_30_gram498_run0Rows.map Grid.ofRows
private theorem box19941_30_gram498_run0_eq : (box19941_30_gram496_right.bind (run row19941Orientation.signs 11 0x75a474b1b7a175a1b741754174baa1b4a5b154b1b731)) = box19941_30_gram498_run0 := by decide +kernel

private theorem box19941_30_gram498_run : box19941_30_gram496_right.bind (run row19941Orientation.signs 11 0x75a474b1b7a175a1b741754174baa1b4a5b154b1b731) = box19941_30_gram498_run0 :=
  box19941_30_gram498_run0_eq

def box19941_30_gram498 : Tree 12 := .close 11 0x75a474b1b7a175a1b741754174baa1b4a5b154b1b731
private theorem box19941_30_gram498_checked : box19941_30_gram498.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram496_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram498_run (by decide +kernel)

def box19941_30_gram496 : Tree 12 := .split 1 0xa1b4 1 11 (86013174373092) box19941_30_gram497 box19941_30_gram498
private theorem box19941_30_gram496_checked : box19941_30_gram496.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram492_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram496_run box19941_30_gram496_left_eq box19941_30_gram496_right_eq box19941_30_gram497_checked box19941_30_gram498_checked

def box19941_30_gram492 : Tree 12 := .split 1 0xb083 4 11 (142149976792583) box19941_30_gram493 box19941_30_gram496
private theorem box19941_30_gram492_checked : box19941_30_gram492.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram490_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram492_run box19941_30_gram492_left_eq box19941_30_gram492_right_eq box19941_30_gram493_checked box19941_30_gram496_checked

def box19941_30_gram490 : Tree 12 := .split 2 0xa1b4b051 3 11 (-97240534856991) box19941_30_gram491 box19941_30_gram492
private theorem box19941_30_gram490_checked : box19941_30_gram490.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram489_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram490_run box19941_30_gram490_left_eq box19941_30_gram490_right_eq box19941_30_gram491_checked box19941_30_gram492_checked

private def box19941_30_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram489_right.bind (run row19941Orientation.signs 32 0xa196a1b4a97491746192916261526532a6b1b691b4916391976192612130321074ba61b9b6a72196a1b4917461526532a6b1b49163919271973161b9b6a7a67491746152653264b1b6916391973193b8b6a764a76194b974a67491747253615265326571b741754174ba63b864a797b4b671b74174bab74174bab74174baa1b454b1b731))).map Grid.toRows)
private def box19941_30_gram499_run0 : Option (Grid 12) := box19941_30_gram499_run0Rows.map Grid.ofRows
private theorem box19941_30_gram499_run0_eq : (box19941_30_gram489_right.bind (run row19941Orientation.signs 32 0xa196a1b4a97491746192916261526532a6b1b691b4916391976192612130321074ba61b9b6a72196a1b4917461526532a6b1b49163919271973161b9b6a7a67491746152653264b1b6916391973193b8b6a764a76194b974a67491747253615265326571b741754174ba63b864a797b4b671b74174bab74174bab74174baa1b454b1b731)) = box19941_30_gram499_run0 := by decide +kernel

private def box19941_30_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram499_run0.bind (run row19941Orientation.signs 32 0xa196a1b4a97491746192916261526532a6b1b691b4916391976192612130321074ba61b9b6a72196a1b4917461526532a6b1b49163919271973161b9b6a7a67491746152))).map Grid.toRows)
private def box19941_30_gram499_run32 : Option (Grid 12) := box19941_30_gram499_run32Rows.map Grid.ofRows
private theorem box19941_30_gram499_run32_eq : (box19941_30_gram499_run0.bind (run row19941Orientation.signs 32 0xa196a1b4a97491746192916261526532a6b1b691b4916391976192612130321074ba61b9b6a72196a1b4917461526532a6b1b49163919271973161b9b6a7a67491746152)) = box19941_30_gram499_run32 := by decide +kernel

private def box19941_30_gram499_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram499_run32.bind (run row19941Orientation.signs 2 0xa196a1b4))).map Grid.toRows)
private def box19941_30_gram499_run64 : Option (Grid 12) := box19941_30_gram499_run64Rows.map Grid.ofRows
private theorem box19941_30_gram499_run64_eq : (box19941_30_gram499_run32.bind (run row19941Orientation.signs 2 0xa196a1b4)) = box19941_30_gram499_run64 := by decide +kernel

private theorem box19941_30_gram499_run : box19941_30_gram489_right.bind (run row19941Orientation.signs 66 0xa196a1b4a97491746192916261526532a6b1b691b4916391976192612130321074ba61b9b6a72196a1b4917461526532a6b1b49163919271973161b9b6a7a67491746152653264b1b6916391973193b8b6a764a76194b974a67491747253615265326571b741754174ba63b864a797b4b671b74174bab74174bab74174baa1b454b1b731) = box19941_30_gram499_run64 :=
  run_from_eq row19941Orientation.signs 32 34 0xa196a1b4a97491746192916261526532a6b1b691b4916391976192612130321074ba61b9b6a72196a1b4917461526532a6b1b49163919271973161b9b6a7a67491746152653264b1b6916391973193b8b6a764a76194b974a67491747253615265326571b741754174ba63b864a797b4b671b74174bab74174bab74174baa1b454b1b731 box19941_30_gram499_run0_eq (run_from_eq row19941Orientation.signs 32 2 0xa196a1b4a97491746192916261526532a6b1b691b4916391976192612130321074ba61b9b6a72196a1b4917461526532a6b1b49163919271973161b9b6a7a67491746152 box19941_30_gram499_run32_eq (box19941_30_gram499_run64_eq))

def box19941_30_gram499 : Tree 12 := .close 66 0xa196a1b4a97491746192916261526532a6b1b691b4916391976192612130321074ba61b9b6a72196a1b4917461526532a6b1b49163919271973161b9b6a7a67491746152653264b1b6916391973193b8b6a764a76194b974a67491747253615265326571b741754174ba63b864a797b4b671b74174bab74174bab74174baa1b454b1b731
private theorem box19941_30_gram499_checked : box19941_30_gram499.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram489_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram499_run (by decide +kernel)

def box19941_30_gram489 : Tree 12 := .split 0 0x0 1 11 (97240534856990) box19941_30_gram490 box19941_30_gram499
private theorem box19941_30_gram489_checked : box19941_30_gram489.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram488_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram489_run box19941_30_gram489_left_eq box19941_30_gram489_right_eq box19941_30_gram490_checked box19941_30_gram499_checked

private def box19941_30_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram488_right.bind (run row19941Orientation.signs 32 0x41bab498a1b7b1a7a187a8b4a1b4b79487947194b984b7849784814397418741874074ba84b974b943b9b49891b4b7a4b984b7848143b48074ba84b974b943b9b7a4b984b784b08474ba84b974b943b893b4b984b78484b0))).map Grid.toRows)
private def box19941_30_gram500_run0 : Option (Grid 12) := box19941_30_gram500_run0Rows.map Grid.ofRows
private theorem box19941_30_gram500_run0_eq : (box19941_30_gram488_right.bind (run row19941Orientation.signs 32 0x41bab498a1b7b1a7a187a8b4a1b4b79487947194b984b7849784814397418741874074ba84b974b943b9b49891b4b7a4b984b7848143b48074ba84b974b943b9b7a4b984b784b08474ba84b974b943b893b4b984b78484b0)) = box19941_30_gram500_run0 := by decide +kernel

private def box19941_30_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram500_run0.bind (run row19941Orientation.signs 12 0x41bab498a1b7b1a7a187a8b4a1b4b79487947194b984b784))).map Grid.toRows)
private def box19941_30_gram500_run32 : Option (Grid 12) := box19941_30_gram500_run32Rows.map Grid.ofRows
private theorem box19941_30_gram500_run32_eq : (box19941_30_gram500_run0.bind (run row19941Orientation.signs 12 0x41bab498a1b7b1a7a187a8b4a1b4b79487947194b984b784)) = box19941_30_gram500_run32 := by decide +kernel

private theorem box19941_30_gram500_run : box19941_30_gram488_right.bind (run row19941Orientation.signs 44 0x41bab498a1b7b1a7a187a8b4a1b4b79487947194b984b7849784814397418741874074ba84b974b943b9b49891b4b7a4b984b7848143b48074ba84b974b943b9b7a4b984b784b08474ba84b974b943b893b4b984b78484b0) = box19941_30_gram500_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x41bab498a1b7b1a7a187a8b4a1b4b79487947194b984b7849784814397418741874074ba84b974b943b9b49891b4b7a4b984b7848143b48074ba84b974b943b9b7a4b984b784b08474ba84b974b943b893b4b984b78484b0 box19941_30_gram500_run0_eq (box19941_30_gram500_run32_eq)

def box19941_30_gram500 : Tree 12 := .close 44 0x41bab498a1b7b1a7a187a8b4a1b4b79487947194b984b7849784814397418741874074ba84b974b943b9b49891b4b7a4b984b7848143b48074ba84b974b943b9b7a4b984b784b08474ba84b974b943b893b4b984b78484b0
private theorem box19941_30_gram500_checked : box19941_30_gram500.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram488_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram500_run (by decide +kernel)

def box19941_30_gram488 : Tree 12 := .split 0 0x0 4 11 (164604697760379) box19941_30_gram489 box19941_30_gram500
private theorem box19941_30_gram488_checked : box19941_30_gram488.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram487_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram488_run box19941_30_gram488_left_eq box19941_30_gram488_right_eq box19941_30_gram489_checked box19941_30_gram500_checked

private def box19941_30_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram487_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_30_gram501_run0 : Option (Grid 12) := box19941_30_gram501_run0Rows.map Grid.ofRows
private theorem box19941_30_gram501_run0_eq : (box19941_30_gram487_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_30_gram501_run0 := by decide +kernel

private theorem box19941_30_gram501_run : box19941_30_gram487_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_30_gram501_run0 :=
  box19941_30_gram501_run0_eq

private def box19941_30_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram501_run0 0 0 4 11 (164604697760379) false).map Grid.toRows)
private def box19941_30_gram501_left : Option (Grid 12) := box19941_30_gram501_leftRows.map Grid.ofRows
private theorem box19941_30_gram501_left_eq : splitChild? row19941Orientation.signs box19941_30_gram501_run0 0 0 4 11 (164604697760379) false = box19941_30_gram501_left := by decide +kernel

private def box19941_30_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram501_run0 0 0 4 11 (164604697760379) true).map Grid.toRows)
private def box19941_30_gram501_right : Option (Grid 12) := box19941_30_gram501_rightRows.map Grid.ofRows
private theorem box19941_30_gram501_right_eq : splitChild? row19941Orientation.signs box19941_30_gram501_run0 0 0 4 11 (164604697760379) true = box19941_30_gram501_right := by decide +kernel

private theorem box19941_30_gram502_run : box19941_30_gram501_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram501_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram501_left

private def box19941_30_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram501_left 0 0 1 11 (97240534856990) false).map Grid.toRows)
private def box19941_30_gram502_left : Option (Grid 12) := box19941_30_gram502_leftRows.map Grid.ofRows
private theorem box19941_30_gram502_left_eq : splitChild? row19941Orientation.signs box19941_30_gram501_left 0 0 1 11 (97240534856990) false = box19941_30_gram502_left := by decide +kernel

private def box19941_30_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram501_left 0 0 1 11 (97240534856990) true).map Grid.toRows)
private def box19941_30_gram502_right : Option (Grid 12) := box19941_30_gram502_rightRows.map Grid.ofRows
private theorem box19941_30_gram502_right_eq : splitChild? row19941Orientation.signs box19941_30_gram501_left 0 0 1 11 (97240534856990) true = box19941_30_gram502_right := by decide +kernel

private def box19941_30_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram502_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_30_gram503_run0 : Option (Grid 12) := box19941_30_gram503_run0Rows.map Grid.ofRows
private theorem box19941_30_gram503_run0_eq : (box19941_30_gram502_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_30_gram503_run0 := by decide +kernel

private theorem box19941_30_gram503_run : box19941_30_gram502_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_30_gram503_run0 :=
  box19941_30_gram503_run0_eq

def box19941_30_gram503 : Tree 12 := .close 1 0xb031
private theorem box19941_30_gram503_checked : box19941_30_gram503.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram502_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram503_run (by decide +kernel)

private def box19941_30_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram502_right.bind (run row19941Orientation.signs 23 0xb362b632b671b251b231b7217230213063206120321021b5b683b253536265326320321021b5b253605250b1b251))).map Grid.toRows)
private def box19941_30_gram504_run0 : Option (Grid 12) := box19941_30_gram504_run0Rows.map Grid.ofRows
private theorem box19941_30_gram504_run0_eq : (box19941_30_gram502_right.bind (run row19941Orientation.signs 23 0xb362b632b671b251b231b7217230213063206120321021b5b683b253536265326320321021b5b253605250b1b251)) = box19941_30_gram504_run0 := by decide +kernel

private theorem box19941_30_gram504_run : box19941_30_gram502_right.bind (run row19941Orientation.signs 23 0xb362b632b671b251b231b7217230213063206120321021b5b683b253536265326320321021b5b253605250b1b251) = box19941_30_gram504_run0 :=
  box19941_30_gram504_run0_eq

def box19941_30_gram504 : Tree 12 := .close 23 0xb362b632b671b251b231b7217230213063206120321021b5b683b253536265326320321021b5b253605250b1b251
private theorem box19941_30_gram504_checked : box19941_30_gram504.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram502_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram504_run (by decide +kernel)

def box19941_30_gram502 : Tree 12 := .split 0 0x0 1 11 (97240534856990) box19941_30_gram503 box19941_30_gram504
private theorem box19941_30_gram502_checked : box19941_30_gram502.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram501_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram502_run box19941_30_gram502_left_eq box19941_30_gram502_right_eq box19941_30_gram503_checked box19941_30_gram504_checked

private def box19941_30_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram501_right.bind (run row19941Orientation.signs 14 0x9653653295419341534163b943b993b843b891b4b694b98454b184b0))).map Grid.toRows)
private def box19941_30_gram505_run0 : Option (Grid 12) := box19941_30_gram505_run0Rows.map Grid.ofRows
private theorem box19941_30_gram505_run0_eq : (box19941_30_gram501_right.bind (run row19941Orientation.signs 14 0x9653653295419341534163b943b993b843b891b4b694b98454b184b0)) = box19941_30_gram505_run0 := by decide +kernel

private theorem box19941_30_gram505_run : box19941_30_gram501_right.bind (run row19941Orientation.signs 14 0x9653653295419341534163b943b993b843b891b4b694b98454b184b0) = box19941_30_gram505_run0 :=
  box19941_30_gram505_run0_eq

def box19941_30_gram505 : Tree 12 := .close 14 0x9653653295419341534163b943b993b843b891b4b694b98454b184b0
private theorem box19941_30_gram505_checked : box19941_30_gram505.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram501_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram505_run (by decide +kernel)

def box19941_30_gram501 : Tree 12 := .split 1 0xb083 4 11 (164604697760379) box19941_30_gram502 box19941_30_gram505
private theorem box19941_30_gram501_checked : box19941_30_gram501.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram487_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram501_run box19941_30_gram501_left_eq box19941_30_gram501_right_eq box19941_30_gram502_checked box19941_30_gram505_checked

def box19941_30_gram487 : Tree 12 := .split 1 0xb051 3 11 (-74785813889195) box19941_30_gram488 box19941_30_gram501
private theorem box19941_30_gram487_checked : box19941_30_gram487.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram465_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram487_run box19941_30_gram487_left_eq box19941_30_gram487_right_eq box19941_30_gram488_checked box19941_30_gram501_checked

def box19941_30_gram465 : Tree 12 := .split 0 0x0 1 11 (74785813889194) box19941_30_gram466 box19941_30_gram487
theorem box19941_30_gram465_checked : box19941_30_gram465.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram215_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram465_run box19941_30_gram465_left_eq box19941_30_gram465_right_eq box19941_30_gram466_checked box19941_30_gram487_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
