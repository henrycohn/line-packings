module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_6_gram463_run : box27686_6_gram462_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram462_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram462_left

private def box27686_6_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram462_left 0 0 1 10 (63891426070676) false).map Grid.toRows)
private def box27686_6_gram463_left : Option (Grid 12) := box27686_6_gram463_leftRows.map Grid.ofRows
private theorem box27686_6_gram463_left_eq : splitChild? row27686Orientation.signs box27686_6_gram462_left 0 0 1 10 (63891426070676) false = box27686_6_gram463_left := by decide +kernel

private def box27686_6_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram462_left 0 0 1 10 (63891426070676) true).map Grid.toRows)
private def box27686_6_gram463_right : Option (Grid 12) := box27686_6_gram463_rightRows.map Grid.ofRows
private theorem box27686_6_gram463_right_eq : splitChild? row27686Orientation.signs box27686_6_gram462_left 0 0 1 10 (63891426070676) true = box27686_6_gram463_right := by decide +kernel

private theorem box27686_6_gram464_run : box27686_6_gram463_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram463_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram463_left

private def box27686_6_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram463_left 0 0 3 7 (84315997921454) false).map Grid.toRows)
private def box27686_6_gram464_left : Option (Grid 12) := box27686_6_gram464_leftRows.map Grid.ofRows
private theorem box27686_6_gram464_left_eq : splitChild? row27686Orientation.signs box27686_6_gram463_left 0 0 3 7 (84315997921454) false = box27686_6_gram464_left := by decide +kernel

private def box27686_6_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram463_left 0 0 3 7 (84315997921454) true).map Grid.toRows)
private def box27686_6_gram464_right : Option (Grid 12) := box27686_6_gram464_rightRows.map Grid.ofRows
private theorem box27686_6_gram464_right_eq : splitChild? row27686Orientation.signs box27686_6_gram463_left 0 0 3 7 (84315997921454) true = box27686_6_gram464_right := by decide +kernel

private theorem box27686_6_gram465_run : box27686_6_gram464_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram464_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram464_left

private def box27686_6_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram464_left 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram465_left : Option (Grid 12) := box27686_6_gram465_leftRows.map Grid.ofRows
private theorem box27686_6_gram465_left_eq : splitChild? row27686Orientation.signs box27686_6_gram464_left 0 0 1 7 (-87423006527693) false = box27686_6_gram465_left := by decide +kernel

private def box27686_6_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram464_left 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram465_right : Option (Grid 12) := box27686_6_gram465_rightRows.map Grid.ofRows
private theorem box27686_6_gram465_right_eq : splitChild? row27686Orientation.signs box27686_6_gram464_left 0 0 1 7 (-87423006527693) true = box27686_6_gram465_right := by decide +kernel

private def box27686_6_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram465_left.bind (run row27686Orientation.signs 7 0x3210213032102130327197317031))).map Grid.toRows)
private def box27686_6_gram466_run0 : Option (Grid 12) := box27686_6_gram466_run0Rows.map Grid.ofRows
private theorem box27686_6_gram466_run0_eq : (box27686_6_gram465_left.bind (run row27686Orientation.signs 7 0x3210213032102130327197317031)) = box27686_6_gram466_run0 := by decide +kernel

private theorem box27686_6_gram466_run : box27686_6_gram465_left.bind (run row27686Orientation.signs 7 0x3210213032102130327197317031) = box27686_6_gram466_run0 :=
  box27686_6_gram466_run0_eq

private def box27686_6_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram466_run0 0 0 1 10 (40359845613659) false).map Grid.toRows)
private def box27686_6_gram466_left : Option (Grid 12) := box27686_6_gram466_leftRows.map Grid.ofRows
private theorem box27686_6_gram466_left_eq : splitChild? row27686Orientation.signs box27686_6_gram466_run0 0 0 1 10 (40359845613659) false = box27686_6_gram466_left := by decide +kernel

private def box27686_6_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram466_run0 0 0 1 10 (40359845613659) true).map Grid.toRows)
private def box27686_6_gram466_right : Option (Grid 12) := box27686_6_gram466_rightRows.map Grid.ofRows
private theorem box27686_6_gram466_right_eq : splitChild? row27686Orientation.signs box27686_6_gram466_run0 0 0 1 10 (40359845613659) true = box27686_6_gram466_right := by decide +kernel

private def box27686_6_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram466_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471))).map Grid.toRows)
private def box27686_6_gram467_run0 : Option (Grid 12) := box27686_6_gram467_run0Rows.map Grid.ofRows
private theorem box27686_6_gram467_run0_eq : (box27686_6_gram466_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471)) = box27686_6_gram467_run0 := by decide +kernel

private theorem box27686_6_gram467_run : box27686_6_gram466_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471) = box27686_6_gram467_run0 :=
  box27686_6_gram467_run0_eq

def box27686_6_gram467 : Tree 12 := .close 6 0x8490983084a7807387a1a471
private theorem box27686_6_gram467_checked : box27686_6_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram466_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram467_run (by decide +kernel)

private def box27686_6_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram466_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471))).map Grid.toRows)
private def box27686_6_gram468_run0 : Option (Grid 12) := box27686_6_gram468_run0Rows.map Grid.ofRows
private theorem box27686_6_gram468_run0_eq : (box27686_6_gram466_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471)) = box27686_6_gram468_run0 := by decide +kernel

private theorem box27686_6_gram468_run : box27686_6_gram466_right.bind (run row27686Orientation.signs 4 0xa341435154a1a471) = box27686_6_gram468_run0 :=
  box27686_6_gram468_run0_eq

private def box27686_6_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram468_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram468_left : Option (Grid 12) := box27686_6_gram468_leftRows.map Grid.ofRows
private theorem box27686_6_gram468_left_eq : splitChild? row27686Orientation.signs box27686_6_gram468_run0 0 0 3 7 (72239506832321) false = box27686_6_gram468_left := by decide +kernel

private def box27686_6_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram468_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram468_right : Option (Grid 12) := box27686_6_gram468_rightRows.map Grid.ofRows
private theorem box27686_6_gram468_right_eq : splitChild? row27686Orientation.signs box27686_6_gram468_run0 0 0 3 7 (72239506832321) true = box27686_6_gram468_right := by decide +kernel

private def box27686_6_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram468_left.bind (run row27686Orientation.signs 10 0x978097409830807387a1403187a3a37143717031))).map Grid.toRows)
private def box27686_6_gram469_run0 : Option (Grid 12) := box27686_6_gram469_run0Rows.map Grid.ofRows
private theorem box27686_6_gram469_run0_eq : (box27686_6_gram468_left.bind (run row27686Orientation.signs 10 0x978097409830807387a1403187a3a37143717031)) = box27686_6_gram469_run0 := by decide +kernel

private theorem box27686_6_gram469_run : box27686_6_gram468_left.bind (run row27686Orientation.signs 10 0x978097409830807387a1403187a3a37143717031) = box27686_6_gram469_run0 :=
  box27686_6_gram469_run0_eq

def box27686_6_gram469 : Tree 12 := .close 10 0x978097409830807387a1403187a3a37143717031
private theorem box27686_6_gram469_checked : box27686_6_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram468_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram469_run (by decide +kernel)

private def box27686_6_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram468_right.bind (run row27686Orientation.signs 26 0x8174849371838173847287a182a19871427187212130321081a782a142a1a271974121303210a273827391732173437132718731))).map Grid.toRows)
private def box27686_6_gram470_run0 : Option (Grid 12) := box27686_6_gram470_run0Rows.map Grid.ofRows
private theorem box27686_6_gram470_run0_eq : (box27686_6_gram468_right.bind (run row27686Orientation.signs 26 0x8174849371838173847287a182a19871427187212130321081a782a142a1a271974121303210a273827391732173437132718731)) = box27686_6_gram470_run0 := by decide +kernel

private theorem box27686_6_gram470_run : box27686_6_gram468_right.bind (run row27686Orientation.signs 26 0x8174849371838173847287a182a19871427187212130321081a782a142a1a271974121303210a273827391732173437132718731) = box27686_6_gram470_run0 :=
  box27686_6_gram470_run0_eq

def box27686_6_gram470 : Tree 12 := .close 26 0x8174849371838173847287a182a19871427187212130321081a782a142a1a271974121303210a273827391732173437132718731
private theorem box27686_6_gram470_checked : box27686_6_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram468_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram470_run (by decide +kernel)

def box27686_6_gram468 : Tree 12 := .split 4 0xa341435154a1a471 3 7 (72239506832321) box27686_6_gram469 box27686_6_gram470
private theorem box27686_6_gram468_checked : box27686_6_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram466_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram468_run box27686_6_gram468_left_eq box27686_6_gram468_right_eq box27686_6_gram469_checked box27686_6_gram470_checked

def box27686_6_gram466 : Tree 12 := .split 7 0x3210213032102130327197317031 1 10 (40359845613659) box27686_6_gram467 box27686_6_gram468
private theorem box27686_6_gram466_checked : box27686_6_gram466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram465_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram466_run box27686_6_gram466_left_eq box27686_6_gram466_right_eq box27686_6_gram467_checked box27686_6_gram468_checked

private def box27686_6_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram465_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_6_gram471_run0 : Option (Grid 12) := box27686_6_gram471_run0Rows.map Grid.ofRows
private theorem box27686_6_gram471_run0_eq : (box27686_6_gram465_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031)) = box27686_6_gram471_run0 := by decide +kernel

private theorem box27686_6_gram471_run : box27686_6_gram465_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031) = box27686_6_gram471_run0 :=
  box27686_6_gram471_run0_eq

def box27686_6_gram471 : Tree 12 := .close 9 0x87418490984084a7807387a1a47184717031
private theorem box27686_6_gram471_checked : box27686_6_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram465_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram471_run (by decide +kernel)

def box27686_6_gram465 : Tree 12 := .split 0 0x0 1 7 (-87423006527693) box27686_6_gram466 box27686_6_gram471
private theorem box27686_6_gram465_checked : box27686_6_gram465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram464_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram465_run box27686_6_gram465_left_eq box27686_6_gram465_right_eq box27686_6_gram466_checked box27686_6_gram471_checked

private theorem box27686_6_gram472_run : box27686_6_gram464_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram464_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram464_right

private def box27686_6_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram464_right 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram472_left : Option (Grid 12) := box27686_6_gram472_leftRows.map Grid.ofRows
private theorem box27686_6_gram472_left_eq : splitChild? row27686Orientation.signs box27686_6_gram464_right 0 0 1 7 (-87423006527693) false = box27686_6_gram472_left := by decide +kernel

private def box27686_6_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram464_right 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram472_right : Option (Grid 12) := box27686_6_gram472_rightRows.map Grid.ofRows
private theorem box27686_6_gram472_right_eq : splitChild? row27686Orientation.signs box27686_6_gram464_right 0 0 1 7 (-87423006527693) true = box27686_6_gram472_right := by decide +kernel

private def box27686_6_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram472_left.bind (run row27686Orientation.signs 14 0x873287a182a1a281a27182712130321071a881a78273217332718731))).map Grid.toRows)
private def box27686_6_gram473_run0 : Option (Grid 12) := box27686_6_gram473_run0Rows.map Grid.ofRows
private theorem box27686_6_gram473_run0_eq : (box27686_6_gram472_left.bind (run row27686Orientation.signs 14 0x873287a182a1a281a27182712130321071a881a78273217332718731)) = box27686_6_gram473_run0 := by decide +kernel

private theorem box27686_6_gram473_run : box27686_6_gram472_left.bind (run row27686Orientation.signs 14 0x873287a182a1a281a27182712130321071a881a78273217332718731) = box27686_6_gram473_run0 :=
  box27686_6_gram473_run0_eq

def box27686_6_gram473 : Tree 12 := .close 14 0x873287a182a1a281a27182712130321071a881a78273217332718731
private theorem box27686_6_gram473_checked : box27686_6_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram472_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram473_run (by decide +kernel)

private def box27686_6_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram472_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471))).map Grid.toRows)
private def box27686_6_gram474_run0 : Option (Grid 12) := box27686_6_gram474_run0Rows.map Grid.ofRows
private theorem box27686_6_gram474_run0_eq : (box27686_6_gram472_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471)) = box27686_6_gram474_run0 := by decide +kernel

private theorem box27686_6_gram474_run : box27686_6_gram472_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a1a4718471) = box27686_6_gram474_run0 :=
  box27686_6_gram474_run0_eq

def box27686_6_gram474 : Tree 12 := .close 9 0x87418490984084a78173807387a1a4718471
private theorem box27686_6_gram474_checked : box27686_6_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram472_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram474_run (by decide +kernel)

def box27686_6_gram472 : Tree 12 := .split 0 0x0 1 7 (-87423006527693) box27686_6_gram473 box27686_6_gram474
private theorem box27686_6_gram472_checked : box27686_6_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram464_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram472_run box27686_6_gram472_left_eq box27686_6_gram472_right_eq box27686_6_gram473_checked box27686_6_gram474_checked

def box27686_6_gram464 : Tree 12 := .split 0 0x0 3 7 (84315997921454) box27686_6_gram465 box27686_6_gram472
private theorem box27686_6_gram464_checked : box27686_6_gram464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram463_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram464_run box27686_6_gram464_left_eq box27686_6_gram464_right_eq box27686_6_gram465_checked box27686_6_gram472_checked

private theorem box27686_6_gram475_run : box27686_6_gram463_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram463_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram463_right

private def box27686_6_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram463_right 0 0 3 7 (84315997921454) false).map Grid.toRows)
private def box27686_6_gram475_left : Option (Grid 12) := box27686_6_gram475_leftRows.map Grid.ofRows
private theorem box27686_6_gram475_left_eq : splitChild? row27686Orientation.signs box27686_6_gram463_right 0 0 3 7 (84315997921454) false = box27686_6_gram475_left := by decide +kernel

private def box27686_6_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram463_right 0 0 3 7 (84315997921454) true).map Grid.toRows)
private def box27686_6_gram475_right : Option (Grid 12) := box27686_6_gram475_rightRows.map Grid.ofRows
private theorem box27686_6_gram475_right_eq : splitChild? row27686Orientation.signs box27686_6_gram463_right 0 0 3 7 (84315997921454) true = box27686_6_gram475_right := by decide +kernel

private theorem box27686_6_gram476_run : box27686_6_gram475_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram475_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram475_left

private def box27686_6_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram475_left 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram476_left : Option (Grid 12) := box27686_6_gram476_leftRows.map Grid.ofRows
private theorem box27686_6_gram476_left_eq : splitChild? row27686Orientation.signs box27686_6_gram475_left 0 0 1 7 (-87423006527693) false = box27686_6_gram476_left := by decide +kernel

private def box27686_6_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram475_left 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram476_right : Option (Grid 12) := box27686_6_gram476_rightRows.map Grid.ofRows
private theorem box27686_6_gram476_right_eq : splitChild? row27686Orientation.signs box27686_6_gram475_left 0 0 1 7 (-87423006527693) true = box27686_6_gram476_right := by decide +kernel

private def box27686_6_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram476_left.bind (run row27686Orientation.signs 3 0x437197317031))).map Grid.toRows)
private def box27686_6_gram477_run0 : Option (Grid 12) := box27686_6_gram477_run0Rows.map Grid.ofRows
private theorem box27686_6_gram477_run0_eq : (box27686_6_gram476_left.bind (run row27686Orientation.signs 3 0x437197317031)) = box27686_6_gram477_run0 := by decide +kernel

private theorem box27686_6_gram477_run : box27686_6_gram476_left.bind (run row27686Orientation.signs 3 0x437197317031) = box27686_6_gram477_run0 :=
  box27686_6_gram477_run0_eq

private def box27686_6_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram477_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram477_left : Option (Grid 12) := box27686_6_gram477_leftRows.map Grid.ofRows
private theorem box27686_6_gram477_left_eq : splitChild? row27686Orientation.signs box27686_6_gram477_run0 0 0 1 10 (87423006527693) false = box27686_6_gram477_left := by decide +kernel

private def box27686_6_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram477_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram477_right : Option (Grid 12) := box27686_6_gram477_rightRows.map Grid.ofRows
private theorem box27686_6_gram477_right_eq : splitChild? row27686Orientation.signs box27686_6_gram477_run0 0 0 1 10 (87423006527693) true = box27686_6_gram477_right := by decide +kernel

private def box27686_6_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram477_left.bind (run row27686Orientation.signs 9 0xa341403143714351a051507375a154a1a471))).map Grid.toRows)
private def box27686_6_gram478_run0 : Option (Grid 12) := box27686_6_gram478_run0Rows.map Grid.ofRows
private theorem box27686_6_gram478_run0_eq : (box27686_6_gram477_left.bind (run row27686Orientation.signs 9 0xa341403143714351a051507375a154a1a471)) = box27686_6_gram478_run0 := by decide +kernel

private theorem box27686_6_gram478_run : box27686_6_gram477_left.bind (run row27686Orientation.signs 9 0xa341403143714351a051507375a154a1a471) = box27686_6_gram478_run0 :=
  box27686_6_gram478_run0_eq

private def box27686_6_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram478_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram478_left : Option (Grid 12) := box27686_6_gram478_leftRows.map Grid.ofRows
private theorem box27686_6_gram478_left_eq : splitChild? row27686Orientation.signs box27686_6_gram478_run0 0 0 3 7 (72239506832321) false = box27686_6_gram478_left := by decide +kernel

private def box27686_6_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram478_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram478_right : Option (Grid 12) := box27686_6_gram478_rightRows.map Grid.ofRows
private theorem box27686_6_gram478_right_eq : splitChild? row27686Orientation.signs box27686_6_gram478_run0 0 0 3 7 (72239506832321) true = box27686_6_gram478_right := by decide +kernel

private def box27686_6_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram478_left.bind (run row27686Orientation.signs 12 0x817484938473817387a19871974087a39173a37143717031))).map Grid.toRows)
private def box27686_6_gram479_run0 : Option (Grid 12) := box27686_6_gram479_run0Rows.map Grid.ofRows
private theorem box27686_6_gram479_run0_eq : (box27686_6_gram478_left.bind (run row27686Orientation.signs 12 0x817484938473817387a19871974087a39173a37143717031)) = box27686_6_gram479_run0 := by decide +kernel

private theorem box27686_6_gram479_run : box27686_6_gram478_left.bind (run row27686Orientation.signs 12 0x817484938473817387a19871974087a39173a37143717031) = box27686_6_gram479_run0 :=
  box27686_6_gram479_run0_eq

def box27686_6_gram479 : Tree 12 := .close 12 0x817484938473817387a19871974087a39173a37143717031
private theorem box27686_6_gram479_checked : box27686_6_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram478_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram479_run (by decide +kernel)

private def box27686_6_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram478_right.bind (run row27686Orientation.signs 16 0x90848493804384a1403184a0984084a787a38493a0738073a371437187317031))).map Grid.toRows)
private def box27686_6_gram480_run0 : Option (Grid 12) := box27686_6_gram480_run0Rows.map Grid.ofRows
private theorem box27686_6_gram480_run0_eq : (box27686_6_gram478_right.bind (run row27686Orientation.signs 16 0x90848493804384a1403184a0984084a787a38493a0738073a371437187317031)) = box27686_6_gram480_run0 := by decide +kernel

private theorem box27686_6_gram480_run : box27686_6_gram478_right.bind (run row27686Orientation.signs 16 0x90848493804384a1403184a0984084a787a38493a0738073a371437187317031) = box27686_6_gram480_run0 :=
  box27686_6_gram480_run0_eq

def box27686_6_gram480 : Tree 12 := .close 16 0x90848493804384a1403184a0984084a787a38493a0738073a371437187317031
private theorem box27686_6_gram480_checked : box27686_6_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram478_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram480_run (by decide +kernel)

def box27686_6_gram478 : Tree 12 := .split 9 0xa341403143714351a051507375a154a1a471 3 7 (72239506832321) box27686_6_gram479 box27686_6_gram480
private theorem box27686_6_gram478_checked : box27686_6_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram477_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram478_run box27686_6_gram478_left_eq box27686_6_gram478_right_eq box27686_6_gram479_checked box27686_6_gram480_checked

private def box27686_6_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram477_right.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471))).map Grid.toRows)
private def box27686_6_gram481_run0 : Option (Grid 12) := box27686_6_gram481_run0Rows.map Grid.ofRows
private theorem box27686_6_gram481_run0_eq : (box27686_6_gram477_right.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471)) = box27686_6_gram481_run0 := by decide +kernel

private theorem box27686_6_gram481_run : box27686_6_gram477_right.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471) = box27686_6_gram481_run0 :=
  box27686_6_gram481_run0_eq

private def box27686_6_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram481_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram481_left : Option (Grid 12) := box27686_6_gram481_leftRows.map Grid.ofRows
private theorem box27686_6_gram481_left_eq : splitChild? row27686Orientation.signs box27686_6_gram481_run0 0 0 3 7 (72239506832321) false = box27686_6_gram481_left := by decide +kernel

private def box27686_6_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram481_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram481_right : Option (Grid 12) := box27686_6_gram481_rightRows.map Grid.ofRows
private theorem box27686_6_gram481_right_eq : splitChild? row27686Orientation.signs box27686_6_gram481_run0 0 0 3 7 (72239506832321) true = box27686_6_gram481_right := by decide +kernel

private def box27686_6_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram481_left.bind (run row27686Orientation.signs 23 0x90749783987387a1874184a084909840974084a787a384938073a3414031984084a787a384938073a37143717031))).map Grid.toRows)
private def box27686_6_gram482_run0 : Option (Grid 12) := box27686_6_gram482_run0Rows.map Grid.ofRows
private theorem box27686_6_gram482_run0_eq : (box27686_6_gram481_left.bind (run row27686Orientation.signs 23 0x90749783987387a1874184a084909840974084a787a384938073a3414031984084a787a384938073a37143717031)) = box27686_6_gram482_run0 := by decide +kernel

private theorem box27686_6_gram482_run : box27686_6_gram481_left.bind (run row27686Orientation.signs 23 0x90749783987387a1874184a084909840974084a787a384938073a3414031984084a787a384938073a37143717031) = box27686_6_gram482_run0 :=
  box27686_6_gram482_run0_eq

def box27686_6_gram482 : Tree 12 := .close 23 0x90749783987387a1874184a084909840974084a787a384938073a3414031984084a787a384938073a37143717031
private theorem box27686_6_gram482_checked : box27686_6_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram481_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram482_run (by decide +kernel)

private def box27686_6_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram481_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031))).map Grid.toRows)
private def box27686_6_gram483_run0 : Option (Grid 12) := box27686_6_gram483_run0Rows.map Grid.ofRows
private theorem box27686_6_gram483_run0_eq : (box27686_6_gram481_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031)) = box27686_6_gram483_run0 := by decide +kernel

private theorem box27686_6_gram483_run : box27686_6_gram481_right.bind (run row27686Orientation.signs 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031) = box27686_6_gram483_run0 :=
  box27686_6_gram483_run0_eq

def box27686_6_gram483 : Tree 12 := .close 16 0x9074978387a19841403187a084a0984084a784939173a0738073437187317031
private theorem box27686_6_gram483_checked : box27686_6_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram481_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram483_run (by decide +kernel)

def box27686_6_gram481 : Tree 12 := .split 8 0xa34140314351a051507375a154a1a471 3 7 (72239506832321) box27686_6_gram482 box27686_6_gram483
private theorem box27686_6_gram481_checked : box27686_6_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram477_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram481_run box27686_6_gram481_left_eq box27686_6_gram481_right_eq box27686_6_gram482_checked box27686_6_gram483_checked

def box27686_6_gram477 : Tree 12 := .split 3 0x437197317031 1 10 (87423006527693) box27686_6_gram478 box27686_6_gram481
private theorem box27686_6_gram477_checked : box27686_6_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram476_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram477_run box27686_6_gram477_left_eq box27686_6_gram477_right_eq box27686_6_gram478_checked box27686_6_gram481_checked

private def box27686_6_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram476_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_6_gram484_run0 : Option (Grid 12) := box27686_6_gram484_run0Rows.map Grid.ofRows
private theorem box27686_6_gram484_run0_eq : (box27686_6_gram476_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_6_gram484_run0 := by decide +kernel

private theorem box27686_6_gram484_run : box27686_6_gram476_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_6_gram484_run0 :=
  box27686_6_gram484_run0_eq

private def box27686_6_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram484_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram484_left : Option (Grid 12) := box27686_6_gram484_leftRows.map Grid.ofRows
private theorem box27686_6_gram484_left_eq : splitChild? row27686Orientation.signs box27686_6_gram484_run0 0 0 1 10 (87423006527693) false = box27686_6_gram484_left := by decide +kernel

private def box27686_6_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram484_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram484_right : Option (Grid 12) := box27686_6_gram484_rightRows.map Grid.ofRows
private theorem box27686_6_gram484_right_eq : splitChild? row27686Orientation.signs box27686_6_gram484_run0 0 0 1 10 (87423006527693) true = box27686_6_gram484_right := by decide +kernel

private def box27686_6_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram484_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_6_gram485_run0 : Option (Grid 12) := box27686_6_gram485_run0Rows.map Grid.ofRows
private theorem box27686_6_gram485_run0_eq : (box27686_6_gram484_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_6_gram485_run0 := by decide +kernel

private theorem box27686_6_gram485_run : box27686_6_gram484_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_6_gram485_run0 :=
  box27686_6_gram485_run0_eq

def box27686_6_gram485 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_6_gram485_checked : box27686_6_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram484_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram485_run (by decide +kernel)

private def box27686_6_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram484_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_6_gram486_run0 : Option (Grid 12) := box27686_6_gram486_run0Rows.map Grid.ofRows
private theorem box27686_6_gram486_run0_eq : (box27686_6_gram484_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_6_gram486_run0 := by decide +kernel

private theorem box27686_6_gram486_run : box27686_6_gram484_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_6_gram486_run0 :=
  box27686_6_gram486_run0_eq

private def box27686_6_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram486_run0 0 0 3 7 (72239506832321) false).map Grid.toRows)
private def box27686_6_gram486_left : Option (Grid 12) := box27686_6_gram486_leftRows.map Grid.ofRows
private theorem box27686_6_gram486_left_eq : splitChild? row27686Orientation.signs box27686_6_gram486_run0 0 0 3 7 (72239506832321) false = box27686_6_gram486_left := by decide +kernel

private def box27686_6_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram486_run0 0 0 3 7 (72239506832321) true).map Grid.toRows)
private def box27686_6_gram486_right : Option (Grid 12) := box27686_6_gram486_rightRows.map Grid.ofRows
private theorem box27686_6_gram486_right_eq : splitChild? row27686Orientation.signs box27686_6_gram486_run0 0 0 3 7 (72239506832321) true = box27686_6_gram486_right := by decide +kernel

private def box27686_6_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram486_left.bind (run row27686Orientation.signs 12 0x817484a084909830a073807387a1403187a3a37143717031))).map Grid.toRows)
private def box27686_6_gram487_run0 : Option (Grid 12) := box27686_6_gram487_run0Rows.map Grid.ofRows
private theorem box27686_6_gram487_run0_eq : (box27686_6_gram486_left.bind (run row27686Orientation.signs 12 0x817484a084909830a073807387a1403187a3a37143717031)) = box27686_6_gram487_run0 := by decide +kernel

private theorem box27686_6_gram487_run : box27686_6_gram486_left.bind (run row27686Orientation.signs 12 0x817484a084909830a073807387a1403187a3a37143717031) = box27686_6_gram487_run0 :=
  box27686_6_gram487_run0_eq

def box27686_6_gram487 : Tree 12 := .close 12 0x817484a084909830a073807387a1403187a3a37143717031
private theorem box27686_6_gram487_checked : box27686_6_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram486_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram487_run (by decide +kernel)

private def box27686_6_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram486_right.bind (run row27686Orientation.signs 11 0x81748741849098308430807387a1403187a3a3714371))).map Grid.toRows)
private def box27686_6_gram488_run0 : Option (Grid 12) := box27686_6_gram488_run0Rows.map Grid.ofRows
private theorem box27686_6_gram488_run0_eq : (box27686_6_gram486_right.bind (run row27686Orientation.signs 11 0x81748741849098308430807387a1403187a3a3714371)) = box27686_6_gram488_run0 := by decide +kernel

private theorem box27686_6_gram488_run : box27686_6_gram486_right.bind (run row27686Orientation.signs 11 0x81748741849098308430807387a1403187a3a3714371) = box27686_6_gram488_run0 :=
  box27686_6_gram488_run0_eq

def box27686_6_gram488 : Tree 12 := .close 11 0x81748741849098308430807387a1403187a3a3714371
private theorem box27686_6_gram488_checked : box27686_6_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram486_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram488_run (by decide +kernel)

def box27686_6_gram486 : Tree 12 := .split 3 0x435154a1a471 3 7 (72239506832321) box27686_6_gram487 box27686_6_gram488
private theorem box27686_6_gram486_checked : box27686_6_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram484_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram486_run box27686_6_gram486_left_eq box27686_6_gram486_right_eq box27686_6_gram487_checked box27686_6_gram488_checked

def box27686_6_gram484 : Tree 12 := .split 2 0x84717031 1 10 (87423006527693) box27686_6_gram485 box27686_6_gram486
private theorem box27686_6_gram484_checked : box27686_6_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram476_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram484_run box27686_6_gram484_left_eq box27686_6_gram484_right_eq box27686_6_gram485_checked box27686_6_gram486_checked

def box27686_6_gram476 : Tree 12 := .split 0 0x0 1 7 (-87423006527693) box27686_6_gram477 box27686_6_gram484
private theorem box27686_6_gram476_checked : box27686_6_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram475_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram476_run box27686_6_gram476_left_eq box27686_6_gram476_right_eq box27686_6_gram477_checked box27686_6_gram484_checked

private def box27686_6_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram475_right.bind (run row27686Orientation.signs 3 0x321021303271))).map Grid.toRows)
private def box27686_6_gram489_run0 : Option (Grid 12) := box27686_6_gram489_run0Rows.map Grid.ofRows
private theorem box27686_6_gram489_run0_eq : (box27686_6_gram475_right.bind (run row27686Orientation.signs 3 0x321021303271)) = box27686_6_gram489_run0 := by decide +kernel

private theorem box27686_6_gram489_run : box27686_6_gram475_right.bind (run row27686Orientation.signs 3 0x321021303271) = box27686_6_gram489_run0 :=
  box27686_6_gram489_run0_eq

private def box27686_6_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram489_run0 0 0 1 7 (-87423006527693) false).map Grid.toRows)
private def box27686_6_gram489_left : Option (Grid 12) := box27686_6_gram489_leftRows.map Grid.ofRows
private theorem box27686_6_gram489_left_eq : splitChild? row27686Orientation.signs box27686_6_gram489_run0 0 0 1 7 (-87423006527693) false = box27686_6_gram489_left := by decide +kernel

private def box27686_6_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram489_run0 0 0 1 7 (-87423006527693) true).map Grid.toRows)
private def box27686_6_gram489_right : Option (Grid 12) := box27686_6_gram489_rightRows.map Grid.ofRows
private theorem box27686_6_gram489_right_eq : splitChild? row27686Orientation.signs box27686_6_gram489_run0 0 0 1 7 (-87423006527693) true = box27686_6_gram489_right := by decide +kernel

private def box27686_6_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram489_left.bind (run row27686Orientation.signs 32 0x817487a184a08490807387a282a1a2712130321084a7827387a021303210a0737032a32198302130321080737032a271a0518431823021303210a2732173507375a1a4714371327187317031))).map Grid.toRows)
private def box27686_6_gram490_run0 : Option (Grid 12) := box27686_6_gram490_run0Rows.map Grid.ofRows
private theorem box27686_6_gram490_run0_eq : (box27686_6_gram489_left.bind (run row27686Orientation.signs 32 0x817487a184a08490807387a282a1a2712130321084a7827387a021303210a0737032a32198302130321080737032a271a0518431823021303210a2732173507375a1a4714371327187317031)) = box27686_6_gram490_run0 := by decide +kernel

private def box27686_6_gram490_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram490_run0.bind (run row27686Orientation.signs 6 0x817487a184a08490807387a2))).map Grid.toRows)
private def box27686_6_gram490_run32 : Option (Grid 12) := box27686_6_gram490_run32Rows.map Grid.ofRows
private theorem box27686_6_gram490_run32_eq : (box27686_6_gram490_run0.bind (run row27686Orientation.signs 6 0x817487a184a08490807387a2)) = box27686_6_gram490_run32 := by decide +kernel

private theorem box27686_6_gram490_run : box27686_6_gram489_left.bind (run row27686Orientation.signs 38 0x817487a184a08490807387a282a1a2712130321084a7827387a021303210a0737032a32198302130321080737032a271a0518431823021303210a2732173507375a1a4714371327187317031) = box27686_6_gram490_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x817487a184a08490807387a282a1a2712130321084a7827387a021303210a0737032a32198302130321080737032a271a0518431823021303210a2732173507375a1a4714371327187317031 box27686_6_gram490_run0_eq (box27686_6_gram490_run32_eq)

def box27686_6_gram490 : Tree 12 := .close 38 0x817487a184a08490807387a282a1a2712130321084a7827387a021303210a0737032a32198302130321080737032a271a0518431823021303210a2732173507375a1a4714371327187317031
private theorem box27686_6_gram490_checked : box27686_6_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram489_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram490_run (by decide +kernel)

private def box27686_6_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram489_right.bind (run row27686Orientation.signs 4 0x8073437187317031))).map Grid.toRows)
private def box27686_6_gram491_run0 : Option (Grid 12) := box27686_6_gram491_run0Rows.map Grid.ofRows
private theorem box27686_6_gram491_run0_eq : (box27686_6_gram489_right.bind (run row27686Orientation.signs 4 0x8073437187317031)) = box27686_6_gram491_run0 := by decide +kernel

private theorem box27686_6_gram491_run : box27686_6_gram489_right.bind (run row27686Orientation.signs 4 0x8073437187317031) = box27686_6_gram491_run0 :=
  box27686_6_gram491_run0_eq

private def box27686_6_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram491_run0 0 0 1 10 (87423006527693) false).map Grid.toRows)
private def box27686_6_gram491_left : Option (Grid 12) := box27686_6_gram491_leftRows.map Grid.ofRows
private theorem box27686_6_gram491_left_eq : splitChild? row27686Orientation.signs box27686_6_gram491_run0 0 0 1 10 (87423006527693) false = box27686_6_gram491_left := by decide +kernel

private def box27686_6_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram491_run0 0 0 1 10 (87423006527693) true).map Grid.toRows)
private def box27686_6_gram491_right : Option (Grid 12) := box27686_6_gram491_rightRows.map Grid.ofRows
private theorem box27686_6_gram491_right_eq : splitChild? row27686Orientation.signs box27686_6_gram491_run0 0 0 1 10 (87423006527693) true = box27686_6_gram491_right := by decide +kernel

private def box27686_6_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram491_left.bind (run row27686Orientation.signs 8 0x87418490984084a78493807387a1a471))).map Grid.toRows)
private def box27686_6_gram492_run0 : Option (Grid 12) := box27686_6_gram492_run0Rows.map Grid.ofRows
private theorem box27686_6_gram492_run0_eq : (box27686_6_gram491_left.bind (run row27686Orientation.signs 8 0x87418490984084a78493807387a1a471)) = box27686_6_gram492_run0 := by decide +kernel

private theorem box27686_6_gram492_run : box27686_6_gram491_left.bind (run row27686Orientation.signs 8 0x87418490984084a78493807387a1a471) = box27686_6_gram492_run0 :=
  box27686_6_gram492_run0_eq

def box27686_6_gram492 : Tree 12 := .close 8 0x87418490984084a78493807387a1a471
private theorem box27686_6_gram492_checked : box27686_6_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram491_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram492_run (by decide +kernel)

private def box27686_6_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram491_right.bind (run row27686Orientation.signs 13 0x8493a051a34140319840849350734351a94184a775a154a1a471))).map Grid.toRows)
private def box27686_6_gram493_run0 : Option (Grid 12) := box27686_6_gram493_run0Rows.map Grid.ofRows
private theorem box27686_6_gram493_run0_eq : (box27686_6_gram491_right.bind (run row27686Orientation.signs 13 0x8493a051a34140319840849350734351a94184a775a154a1a471)) = box27686_6_gram493_run0 := by decide +kernel

private theorem box27686_6_gram493_run : box27686_6_gram491_right.bind (run row27686Orientation.signs 13 0x8493a051a34140319840849350734351a94184a775a154a1a471) = box27686_6_gram493_run0 :=
  box27686_6_gram493_run0_eq

private def box27686_6_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram493_run0 0 0 3 7 (96392489010586) false).map Grid.toRows)
private def box27686_6_gram493_left : Option (Grid 12) := box27686_6_gram493_leftRows.map Grid.ofRows
private theorem box27686_6_gram493_left_eq : splitChild? row27686Orientation.signs box27686_6_gram493_run0 0 0 3 7 (96392489010586) false = box27686_6_gram493_left := by decide +kernel

private def box27686_6_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram493_run0 0 0 3 7 (96392489010586) true).map Grid.toRows)
private def box27686_6_gram493_right : Option (Grid 12) := box27686_6_gram493_rightRows.map Grid.ofRows
private theorem box27686_6_gram493_right_eq : splitChild? row27686Orientation.signs box27686_6_gram493_run0 0 0 3 7 (96392489010586) true = box27686_6_gram493_right := by decide +kernel

private def box27686_6_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram493_left.bind (run row27686Orientation.signs 12 0x84a08493403198a0a9409840a983a0738073a37143717031))).map Grid.toRows)
private def box27686_6_gram494_run0 : Option (Grid 12) := box27686_6_gram494_run0Rows.map Grid.ofRows
private theorem box27686_6_gram494_run0_eq : (box27686_6_gram493_left.bind (run row27686Orientation.signs 12 0x84a08493403198a0a9409840a983a0738073a37143717031)) = box27686_6_gram494_run0 := by decide +kernel

private theorem box27686_6_gram494_run : box27686_6_gram493_left.bind (run row27686Orientation.signs 12 0x84a08493403198a0a9409840a983a0738073a37143717031) = box27686_6_gram494_run0 :=
  box27686_6_gram494_run0_eq

private def box27686_6_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram494_run0 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram494_left : Option (Grid 12) := box27686_6_gram494_leftRows.map Grid.ofRows
private theorem box27686_6_gram494_left_eq : splitChild? row27686Orientation.signs box27686_6_gram494_run0 0 0 1 7 (-75657216299185) false = box27686_6_gram494_left := by decide +kernel

private def box27686_6_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram494_run0 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram494_right : Option (Grid 12) := box27686_6_gram494_rightRows.map Grid.ofRows
private theorem box27686_6_gram494_right_eq : splitChild? row27686Orientation.signs box27686_6_gram494_run0 0 0 1 7 (-75657216299185) true = box27686_6_gram494_right := by decide +kernel

private def box27686_6_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram494_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371))).map Grid.toRows)
private def box27686_6_gram495_run0 : Option (Grid 12) := box27686_6_gram495_run0Rows.map Grid.ofRows
private theorem box27686_6_gram495_run0_eq : (box27686_6_gram494_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371)) = box27686_6_gram495_run0 := by decide +kernel

private theorem box27686_6_gram495_run : box27686_6_gram494_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371) = box27686_6_gram495_run0 :=
  box27686_6_gram495_run0_eq

def box27686_6_gram495 : Tree 12 := .close 4 0xa094a983a471a371
private theorem box27686_6_gram495_checked : box27686_6_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram494_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram495_run (by decide +kernel)

private def box27686_6_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram494_right.bind (run row27686Orientation.signs 16 0x9840983040a984a790a480a4a094a08487a38493a9838043a471a37143718741))).map Grid.toRows)
private def box27686_6_gram496_run0 : Option (Grid 12) := box27686_6_gram496_run0Rows.map Grid.ofRows
private theorem box27686_6_gram496_run0_eq : (box27686_6_gram494_right.bind (run row27686Orientation.signs 16 0x9840983040a984a790a480a4a094a08487a38493a9838043a471a37143718741)) = box27686_6_gram496_run0 := by decide +kernel

private theorem box27686_6_gram496_run : box27686_6_gram494_right.bind (run row27686Orientation.signs 16 0x9840983040a984a790a480a4a094a08487a38493a9838043a471a37143718741) = box27686_6_gram496_run0 :=
  box27686_6_gram496_run0_eq

def box27686_6_gram496 : Tree 12 := .close 16 0x9840983040a984a790a480a4a094a08487a38493a9838043a471a37143718741
private theorem box27686_6_gram496_checked : box27686_6_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram494_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram496_run (by decide +kernel)

def box27686_6_gram494 : Tree 12 := .split 12 0x84a08493403198a0a9409840a983a0738073a37143717031 1 7 (-75657216299185) box27686_6_gram495 box27686_6_gram496
private theorem box27686_6_gram494_checked : box27686_6_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram493_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram494_run box27686_6_gram494_left_eq box27686_6_gram494_right_eq box27686_6_gram495_checked box27686_6_gram496_checked

private def box27686_6_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram493_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031))).map Grid.toRows)
private def box27686_6_gram497_run0 : Option (Grid 12) := box27686_6_gram497_run0Rows.map Grid.ofRows
private theorem box27686_6_gram497_run0_eq : (box27686_6_gram493_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031)) = box27686_6_gram497_run0 := by decide +kernel

private theorem box27686_6_gram497_run : box27686_6_gram493_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031) = box27686_6_gram497_run0 :=
  box27686_6_gram497_run0_eq

def box27686_6_gram497 : Tree 12 := .close 14 0x917497839183817387a198a087a0a940a9839173a0738073a3717031
private theorem box27686_6_gram497_checked : box27686_6_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram493_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram497_run (by decide +kernel)

def box27686_6_gram493 : Tree 12 := .split 13 0x8493a051a34140319840849350734351a94184a775a154a1a471 3 7 (96392489010586) box27686_6_gram494 box27686_6_gram497
private theorem box27686_6_gram493_checked : box27686_6_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram491_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram493_run box27686_6_gram493_left_eq box27686_6_gram493_right_eq box27686_6_gram494_checked box27686_6_gram497_checked

def box27686_6_gram491 : Tree 12 := .split 4 0x8073437187317031 1 10 (87423006527693) box27686_6_gram492 box27686_6_gram493
private theorem box27686_6_gram491_checked : box27686_6_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram489_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram491_run box27686_6_gram491_left_eq box27686_6_gram491_right_eq box27686_6_gram492_checked box27686_6_gram493_checked

def box27686_6_gram489 : Tree 12 := .split 3 0x321021303271 1 7 (-87423006527693) box27686_6_gram490 box27686_6_gram491
private theorem box27686_6_gram489_checked : box27686_6_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram475_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram489_run box27686_6_gram489_left_eq box27686_6_gram489_right_eq box27686_6_gram490_checked box27686_6_gram491_checked

def box27686_6_gram475 : Tree 12 := .split 0 0x0 3 7 (84315997921454) box27686_6_gram476 box27686_6_gram489
private theorem box27686_6_gram475_checked : box27686_6_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram463_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram475_run box27686_6_gram475_left_eq box27686_6_gram475_right_eq box27686_6_gram476_checked box27686_6_gram489_checked

def box27686_6_gram463 : Tree 12 := .split 0 0x0 1 10 (63891426070676) box27686_6_gram464 box27686_6_gram475
theorem box27686_6_gram463_checked : box27686_6_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram462_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram463_run box27686_6_gram463_left_eq box27686_6_gram463_right_eq box27686_6_gram464_checked box27686_6_gram475_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
