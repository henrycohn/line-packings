module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram381_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_24_gram465_run0 : Option (Grid 12) := box12112_24_gram465_run0Rows.map Grid.ofRows
private theorem box12112_24_gram465_run0_eq : (box12112_24_gram381_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_24_gram465_run0 := by decide +kernel

private theorem box12112_24_gram465_run : box12112_24_gram381_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_24_gram465_run0 :=
  box12112_24_gram465_run0_eq

private def box12112_24_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram465_run0 0 0 2 3 (58483156332686) false).map Grid.toRows)
private def box12112_24_gram465_left : Option (Grid 12) := box12112_24_gram465_leftRows.map Grid.ofRows
private theorem box12112_24_gram465_left_eq : splitChild? row12112Orientation.signs box12112_24_gram465_run0 0 0 2 3 (58483156332686) false = box12112_24_gram465_left := by decide +kernel

private def box12112_24_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram465_run0 0 0 2 3 (58483156332686) true).map Grid.toRows)
private def box12112_24_gram465_right : Option (Grid 12) := box12112_24_gram465_rightRows.map Grid.ofRows
private theorem box12112_24_gram465_right_eq : splitChild? row12112Orientation.signs box12112_24_gram465_run0 0 0 2 3 (58483156332686) true = box12112_24_gram465_right := by decide +kernel

private def box12112_24_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram465_left.bind (run row12112Orientation.signs 8 0x92839362928660828632865265322130))).map Grid.toRows)
private def box12112_24_gram466_run0 : Option (Grid 12) := box12112_24_gram466_run0Rows.map Grid.ofRows
private theorem box12112_24_gram466_run0_eq : (box12112_24_gram465_left.bind (run row12112Orientation.signs 8 0x92839362928660828632865265322130)) = box12112_24_gram466_run0 := by decide +kernel

private theorem box12112_24_gram466_run : box12112_24_gram465_left.bind (run row12112Orientation.signs 8 0x92839362928660828632865265322130) = box12112_24_gram466_run0 :=
  box12112_24_gram466_run0_eq

private def box12112_24_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram466_run0 0 0 3 6 (-51665818543026) false).map Grid.toRows)
private def box12112_24_gram466_left : Option (Grid 12) := box12112_24_gram466_leftRows.map Grid.ofRows
private theorem box12112_24_gram466_left_eq : splitChild? row12112Orientation.signs box12112_24_gram466_run0 0 0 3 6 (-51665818543026) false = box12112_24_gram466_left := by decide +kernel

private def box12112_24_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram466_run0 0 0 3 6 (-51665818543026) true).map Grid.toRows)
private def box12112_24_gram466_right : Option (Grid 12) := box12112_24_gram466_rightRows.map Grid.ofRows
private theorem box12112_24_gram466_right_eq : splitChild? row12112Orientation.signs box12112_24_gram466_run0 0 0 3 6 (-51665818543026) true = box12112_24_gram466_right := by decide +kernel

private def box12112_24_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram466_left.bind (run row12112Orientation.signs 1 0x9362))).map Grid.toRows)
private def box12112_24_gram467_run0 : Option (Grid 12) := box12112_24_gram467_run0Rows.map Grid.ofRows
private theorem box12112_24_gram467_run0_eq : (box12112_24_gram466_left.bind (run row12112Orientation.signs 1 0x9362)) = box12112_24_gram467_run0 := by decide +kernel

private theorem box12112_24_gram467_run : box12112_24_gram466_left.bind (run row12112Orientation.signs 1 0x9362) = box12112_24_gram467_run0 :=
  box12112_24_gram467_run0_eq

private def box12112_24_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram467_run0 0 0 2 8 (-49315370295798) false).map Grid.toRows)
private def box12112_24_gram467_left : Option (Grid 12) := box12112_24_gram467_leftRows.map Grid.ofRows
private theorem box12112_24_gram467_left_eq : splitChild? row12112Orientation.signs box12112_24_gram467_run0 0 0 2 8 (-49315370295798) false = box12112_24_gram467_left := by decide +kernel

private def box12112_24_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram467_run0 0 0 2 8 (-49315370295798) true).map Grid.toRows)
private def box12112_24_gram467_right : Option (Grid 12) := box12112_24_gram467_rightRows.map Grid.ofRows
private theorem box12112_24_gram467_right_eq : splitChild? row12112Orientation.signs box12112_24_gram467_run0 0 0 2 8 (-49315370295798) true = box12112_24_gram467_right := by decide +kernel

private def box12112_24_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram467_left.bind (run row12112Orientation.signs 2 0x42989283))).map Grid.toRows)
private def box12112_24_gram468_run0 : Option (Grid 12) := box12112_24_gram468_run0Rows.map Grid.ofRows
private theorem box12112_24_gram468_run0_eq : (box12112_24_gram467_left.bind (run row12112Orientation.signs 2 0x42989283)) = box12112_24_gram468_run0 := by decide +kernel

private theorem box12112_24_gram468_run : box12112_24_gram467_left.bind (run row12112Orientation.signs 2 0x42989283) = box12112_24_gram468_run0 :=
  box12112_24_gram468_run0_eq

private def box12112_24_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram468_run0 0 0 2 3 (42535658908572) false).map Grid.toRows)
private def box12112_24_gram468_left : Option (Grid 12) := box12112_24_gram468_leftRows.map Grid.ofRows
private theorem box12112_24_gram468_left_eq : splitChild? row12112Orientation.signs box12112_24_gram468_run0 0 0 2 3 (42535658908572) false = box12112_24_gram468_left := by decide +kernel

private def box12112_24_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram468_run0 0 0 2 3 (42535658908572) true).map Grid.toRows)
private def box12112_24_gram468_right : Option (Grid 12) := box12112_24_gram468_rightRows.map Grid.ofRows
private theorem box12112_24_gram468_right_eq : splitChild? row12112Orientation.signs box12112_24_gram468_run0 0 0 2 3 (42535658908572) true = box12112_24_gram468_right := by decide +kernel

private def box12112_24_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram468_left.bind (run row12112Orientation.signs 7 0x8431842143212180813280322130))).map Grid.toRows)
private def box12112_24_gram469_run0 : Option (Grid 12) := box12112_24_gram469_run0Rows.map Grid.ofRows
private theorem box12112_24_gram469_run0_eq : (box12112_24_gram468_left.bind (run row12112Orientation.signs 7 0x8431842143212180813280322130)) = box12112_24_gram469_run0 := by decide +kernel

private theorem box12112_24_gram469_run : box12112_24_gram468_left.bind (run row12112Orientation.signs 7 0x8431842143212180813280322130) = box12112_24_gram469_run0 :=
  box12112_24_gram469_run0_eq

def box12112_24_gram469 : Tree 12 := .close 7 0x8431842143212180813280322130
private theorem box12112_24_gram469_checked : box12112_24_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram468_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram469_run (by decide +kernel)

private def box12112_24_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram468_right.bind (run row12112Orientation.signs 5 0x81438432813243212130))).map Grid.toRows)
private def box12112_24_gram470_run0 : Option (Grid 12) := box12112_24_gram470_run0Rows.map Grid.ofRows
private theorem box12112_24_gram470_run0_eq : (box12112_24_gram468_right.bind (run row12112Orientation.signs 5 0x81438432813243212130)) = box12112_24_gram470_run0 := by decide +kernel

private theorem box12112_24_gram470_run : box12112_24_gram468_right.bind (run row12112Orientation.signs 5 0x81438432813243212130) = box12112_24_gram470_run0 :=
  box12112_24_gram470_run0_eq

def box12112_24_gram470 : Tree 12 := .close 5 0x81438432813243212130
private theorem box12112_24_gram470_checked : box12112_24_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram468_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram470_run (by decide +kernel)

def box12112_24_gram468 : Tree 12 := .split 2 0x42989283 2 3 (42535658908572) box12112_24_gram469 box12112_24_gram470
private theorem box12112_24_gram468_checked : box12112_24_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram467_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram468_run box12112_24_gram468_left_eq box12112_24_gram468_right_eq box12112_24_gram469_checked box12112_24_gram470_checked

private def box12112_24_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram467_right.bind (run row12112Orientation.signs 8 0x84318421432121304298328686328132))).map Grid.toRows)
private def box12112_24_gram471_run0 : Option (Grid 12) := box12112_24_gram471_run0Rows.map Grid.ofRows
private theorem box12112_24_gram471_run0_eq : (box12112_24_gram467_right.bind (run row12112Orientation.signs 8 0x84318421432121304298328686328132)) = box12112_24_gram471_run0 := by decide +kernel

private theorem box12112_24_gram471_run : box12112_24_gram467_right.bind (run row12112Orientation.signs 8 0x84318421432121304298328686328132) = box12112_24_gram471_run0 :=
  box12112_24_gram471_run0_eq

def box12112_24_gram471 : Tree 12 := .close 8 0x84318421432121304298328686328132
private theorem box12112_24_gram471_checked : box12112_24_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram467_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram471_run (by decide +kernel)

def box12112_24_gram467 : Tree 12 := .split 1 0x9362 2 8 (-49315370295798) box12112_24_gram468 box12112_24_gram471
private theorem box12112_24_gram467_checked : box12112_24_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram466_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram467_run box12112_24_gram467_left_eq box12112_24_gram467_right_eq box12112_24_gram468_checked box12112_24_gram471_checked

private def box12112_24_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram466_right.bind (run row12112Orientation.signs 16 0x4382438184318421432121304298328692838263816363829362863261326130))).map Grid.toRows)
private def box12112_24_gram472_run0 : Option (Grid 12) := box12112_24_gram472_run0Rows.map Grid.ofRows
private theorem box12112_24_gram472_run0_eq : (box12112_24_gram466_right.bind (run row12112Orientation.signs 16 0x4382438184318421432121304298328692838263816363829362863261326130)) = box12112_24_gram472_run0 := by decide +kernel

private theorem box12112_24_gram472_run : box12112_24_gram466_right.bind (run row12112Orientation.signs 16 0x4382438184318421432121304298328692838263816363829362863261326130) = box12112_24_gram472_run0 :=
  box12112_24_gram472_run0_eq

def box12112_24_gram472 : Tree 12 := .close 16 0x4382438184318421432121304298328692838263816363829362863261326130
private theorem box12112_24_gram472_checked : box12112_24_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram466_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram472_run (by decide +kernel)

def box12112_24_gram466 : Tree 12 := .split 8 0x92839362928660828632865265322130 3 6 (-51665818543026) box12112_24_gram467 box12112_24_gram472
private theorem box12112_24_gram466_checked : box12112_24_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram465_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram466_run box12112_24_gram466_left_eq box12112_24_gram466_right_eq box12112_24_gram467_checked box12112_24_gram472_checked

private def box12112_24_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram465_right.bind (run row12112Orientation.signs 9 0x204142314031428543818421421081322130))).map Grid.toRows)
private def box12112_24_gram473_run0 : Option (Grid 12) := box12112_24_gram473_run0Rows.map Grid.ofRows
private theorem box12112_24_gram473_run0_eq : (box12112_24_gram465_right.bind (run row12112Orientation.signs 9 0x204142314031428543818421421081322130)) = box12112_24_gram473_run0 := by decide +kernel

private theorem box12112_24_gram473_run : box12112_24_gram465_right.bind (run row12112Orientation.signs 9 0x204142314031428543818421421081322130) = box12112_24_gram473_run0 :=
  box12112_24_gram473_run0_eq

def box12112_24_gram473 : Tree 12 := .close 9 0x204142314031428543818421421081322130
private theorem box12112_24_gram473_checked : box12112_24_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram465_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram473_run (by decide +kernel)

def box12112_24_gram465 : Tree 12 := .split 1 0x4285 2 3 (58483156332686) box12112_24_gram466 box12112_24_gram473
theorem box12112_24_gram465_checked : box12112_24_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram381_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram465_run box12112_24_gram465_left_eq box12112_24_gram465_right_eq box12112_24_gram466_checked box12112_24_gram473_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
