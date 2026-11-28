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
private def box27686_9_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram251_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
private def box27686_9_gram252_run0 : Option (Grid 12) := box27686_9_gram252_run0Rows.map Grid.ofRows
private theorem box27686_9_gram252_run0_eq : (box27686_9_gram251_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_9_gram252_run0 := by decide +kernel

private theorem box27686_9_gram252_run : box27686_9_gram251_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_9_gram252_run0 :=
  box27686_9_gram252_run0_eq

private def box27686_9_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram252_run0 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram252_left : Option (Grid 12) := box27686_9_gram252_leftRows.map Grid.ofRows
private theorem box27686_9_gram252_left_eq : splitChild? row27686Orientation.signs box27686_9_gram252_run0 0 0 1 7 (-88640651402745) false = box27686_9_gram252_left := by decide +kernel

private def box27686_9_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram252_run0 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram252_right : Option (Grid 12) := box27686_9_gram252_rightRows.map Grid.ofRows
private theorem box27686_9_gram252_right_eq : splitChild? row27686Orientation.signs box27686_9_gram252_run0 0 0 1 7 (-88640651402745) true = box27686_9_gram252_right := by decide +kernel

private def box27686_9_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram252_left.bind (run row27686Orientation.signs 5 0x9741a931403191434371))).map Grid.toRows)
private def box27686_9_gram253_run0 : Option (Grid 12) := box27686_9_gram253_run0Rows.map Grid.ofRows
private theorem box27686_9_gram253_run0_eq : (box27686_9_gram252_left.bind (run row27686Orientation.signs 5 0x9741a931403191434371)) = box27686_9_gram253_run0 := by decide +kernel

private theorem box27686_9_gram253_run : box27686_9_gram252_left.bind (run row27686Orientation.signs 5 0x9741a931403191434371) = box27686_9_gram253_run0 :=
  box27686_9_gram253_run0_eq

private def box27686_9_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram253_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram253_left : Option (Grid 12) := box27686_9_gram253_leftRows.map Grid.ofRows
private theorem box27686_9_gram253_left_eq : splitChild? row27686Orientation.signs box27686_9_gram253_run0 0 0 1 10 (135438415910916) false = box27686_9_gram253_left := by decide +kernel

private def box27686_9_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram253_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram253_right : Option (Grid 12) := box27686_9_gram253_rightRows.map Grid.ofRows
private theorem box27686_9_gram253_right_eq : splitChild? row27686Orientation.signs box27686_9_gram253_run0 0 0 1 10 (135438415910916) true = box27686_9_gram253_right := by decide +kernel

private def box27686_9_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram253_left.bind (run row27686Orientation.signs 2 0xa041a471))).map Grid.toRows)
private def box27686_9_gram254_run0 : Option (Grid 12) := box27686_9_gram254_run0Rows.map Grid.ofRows
private theorem box27686_9_gram254_run0_eq : (box27686_9_gram253_left.bind (run row27686Orientation.signs 2 0xa041a471)) = box27686_9_gram254_run0 := by decide +kernel

private theorem box27686_9_gram254_run : box27686_9_gram253_left.bind (run row27686Orientation.signs 2 0xa041a471) = box27686_9_gram254_run0 :=
  box27686_9_gram254_run0_eq

private def box27686_9_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram254_run0 0 0 3 7 (-23039055209433) false).map Grid.toRows)
private def box27686_9_gram254_left : Option (Grid 12) := box27686_9_gram254_leftRows.map Grid.ofRows
private theorem box27686_9_gram254_left_eq : splitChild? row27686Orientation.signs box27686_9_gram254_run0 0 0 3 7 (-23039055209433) false = box27686_9_gram254_left := by decide +kernel

private def box27686_9_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram254_run0 0 0 3 7 (-23039055209433) true).map Grid.toRows)
private def box27686_9_gram254_right : Option (Grid 12) := box27686_9_gram254_rightRows.map Grid.ofRows
private theorem box27686_9_gram254_right_eq : splitChild? row27686Orientation.signs box27686_9_gram254_run0 0 0 3 7 (-23039055209433) true = box27686_9_gram254_right := by decide +kernel

private theorem box27686_9_gram255_run : box27686_9_gram254_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram254_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram254_left

private def box27686_9_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram254_left 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram255_left : Option (Grid 12) := box27686_9_gram255_leftRows.map Grid.ofRows
private theorem box27686_9_gram255_left_eq : splitChild? row27686Orientation.signs box27686_9_gram254_left 0 0 1 7 (-100340092529788) false = box27686_9_gram255_left := by decide +kernel

private def box27686_9_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram254_left 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram255_right : Option (Grid 12) := box27686_9_gram255_rightRows.map Grid.ofRows
private theorem box27686_9_gram255_right_eq : splitChild? row27686Orientation.signs box27686_9_gram254_left 0 0 1 7 (-100340092529788) true = box27686_9_gram255_right := by decide +kernel

private def box27686_9_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram255_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_9_gram256_run0 : Option (Grid 12) := box27686_9_gram256_run0Rows.map Grid.ofRows
private theorem box27686_9_gram256_run0_eq : (box27686_9_gram255_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_9_gram256_run0 := by decide +kernel

private theorem box27686_9_gram256_run : box27686_9_gram255_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_9_gram256_run0 :=
  box27686_9_gram256_run0_eq

def box27686_9_gram256 : Tree 12 := .close 2 0x71434371
private theorem box27686_9_gram256_checked : box27686_9_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram255_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram256_run (by decide +kernel)

private def box27686_9_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram255_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_9_gram257_run0 : Option (Grid 12) := box27686_9_gram257_run0Rows.map Grid.ofRows
private theorem box27686_9_gram257_run0_eq : (box27686_9_gram255_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_9_gram257_run0 := by decide +kernel

private theorem box27686_9_gram257_run : box27686_9_gram255_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_9_gram257_run0 :=
  box27686_9_gram257_run0_eq

def box27686_9_gram257 : Tree 12 := .close 2 0x71434371
private theorem box27686_9_gram257_checked : box27686_9_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram255_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram257_run (by decide +kernel)

def box27686_9_gram255 : Tree 12 := .split 0 0x0 1 7 (-100340092529788) box27686_9_gram256 box27686_9_gram257
private theorem box27686_9_gram255_checked : box27686_9_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram254_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram255_run box27686_9_gram255_left_eq box27686_9_gram255_right_eq box27686_9_gram256_checked box27686_9_gram257_checked

private def box27686_9_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram254_right.bind (run row27686Orientation.signs 7 0x9173a940974087a3a073a3717031))).map Grid.toRows)
private def box27686_9_gram258_run0 : Option (Grid 12) := box27686_9_gram258_run0Rows.map Grid.ofRows
private theorem box27686_9_gram258_run0_eq : (box27686_9_gram254_right.bind (run row27686Orientation.signs 7 0x9173a940974087a3a073a3717031)) = box27686_9_gram258_run0 := by decide +kernel

private theorem box27686_9_gram258_run : box27686_9_gram254_right.bind (run row27686Orientation.signs 7 0x9173a940974087a3a073a3717031) = box27686_9_gram258_run0 :=
  box27686_9_gram258_run0_eq

private def box27686_9_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram258_run0 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram258_left : Option (Grid 12) := box27686_9_gram258_leftRows.map Grid.ofRows
private theorem box27686_9_gram258_left_eq : splitChild? row27686Orientation.signs box27686_9_gram258_run0 0 0 1 7 (-100340092529788) false = box27686_9_gram258_left := by decide +kernel

private def box27686_9_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram258_run0 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram258_right : Option (Grid 12) := box27686_9_gram258_rightRows.map Grid.ofRows
private theorem box27686_9_gram258_right_eq : splitChild? row27686Orientation.signs box27686_9_gram258_run0 0 0 1 7 (-100340092529788) true = box27686_9_gram258_right := by decide +kernel

private def box27686_9_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram258_left.bind (run row27686Orientation.signs 15 0xa094a0848493a9839873807380919871a041403187a3a471a37143717031))).map Grid.toRows)
private def box27686_9_gram259_run0 : Option (Grid 12) := box27686_9_gram259_run0Rows.map Grid.ofRows
private theorem box27686_9_gram259_run0_eq : (box27686_9_gram258_left.bind (run row27686Orientation.signs 15 0xa094a0848493a9839873807380919871a041403187a3a471a37143717031)) = box27686_9_gram259_run0 := by decide +kernel

private theorem box27686_9_gram259_run : box27686_9_gram258_left.bind (run row27686Orientation.signs 15 0xa094a0848493a9839873807380919871a041403187a3a471a37143717031) = box27686_9_gram259_run0 :=
  box27686_9_gram259_run0_eq

def box27686_9_gram259 : Tree 12 := .close 15 0xa094a0848493a9839873807380919871a041403187a3a471a37143717031
private theorem box27686_9_gram259_checked : box27686_9_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram258_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram259_run (by decide +kernel)

private def box27686_9_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram258_right.bind (run row27686Orientation.signs 32 0x215353b2b382b562b532327073a852b6b265b2a382a3b573a273827352732173b781a37187417031327073a8b398a387b79487938493b193987391738173847153718741974084a797a387a375a390a387938493a983a07375a19871a37143717031))).map Grid.toRows)
private def box27686_9_gram260_run0 : Option (Grid 12) := box27686_9_gram260_run0Rows.map Grid.ofRows
private theorem box27686_9_gram260_run0_eq : (box27686_9_gram258_right.bind (run row27686Orientation.signs 32 0x215353b2b382b562b532327073a852b6b265b2a382a3b573a273827352732173b781a37187417031327073a8b398a387b79487938493b193987391738173847153718741974084a797a387a375a390a387938493a983a07375a19871a37143717031)) = box27686_9_gram260_run0 := by decide +kernel

private def box27686_9_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram260_run0.bind (run row27686Orientation.signs 17 0x215353b2b382b562b532327073a852b6b265b2a382a3b573a273827352732173b781))).map Grid.toRows)
private def box27686_9_gram260_run32 : Option (Grid 12) := box27686_9_gram260_run32Rows.map Grid.ofRows
private theorem box27686_9_gram260_run32_eq : (box27686_9_gram260_run0.bind (run row27686Orientation.signs 17 0x215353b2b382b562b532327073a852b6b265b2a382a3b573a273827352732173b781)) = box27686_9_gram260_run32 := by decide +kernel

private theorem box27686_9_gram260_run : box27686_9_gram258_right.bind (run row27686Orientation.signs 49 0x215353b2b382b562b532327073a852b6b265b2a382a3b573a273827352732173b781a37187417031327073a8b398a387b79487938493b193987391738173847153718741974084a797a387a375a390a387938493a983a07375a19871a37143717031) = box27686_9_gram260_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x215353b2b382b562b532327073a852b6b265b2a382a3b573a273827352732173b781a37187417031327073a8b398a387b79487938493b193987391738173847153718741974084a797a387a375a390a387938493a983a07375a19871a37143717031 box27686_9_gram260_run0_eq (box27686_9_gram260_run32_eq)

def box27686_9_gram260 : Tree 12 := .close 49 0x215353b2b382b562b532327073a852b6b265b2a382a3b573a273827352732173b781a37187417031327073a8b398a387b79487938493b193987391738173847153718741974084a797a387a375a390a387938493a983a07375a19871a37143717031
private theorem box27686_9_gram260_checked : box27686_9_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram258_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram260_run (by decide +kernel)

def box27686_9_gram258 : Tree 12 := .split 7 0x9173a940974087a3a073a3717031 1 7 (-100340092529788) box27686_9_gram259 box27686_9_gram260
private theorem box27686_9_gram258_checked : box27686_9_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram254_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram258_run box27686_9_gram258_left_eq box27686_9_gram258_right_eq box27686_9_gram259_checked box27686_9_gram260_checked

def box27686_9_gram254 : Tree 12 := .split 2 0xa041a471 3 7 (-23039055209433) box27686_9_gram255 box27686_9_gram258
private theorem box27686_9_gram254_checked : box27686_9_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram253_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram254_run box27686_9_gram254_left_eq box27686_9_gram254_right_eq box27686_9_gram255_checked box27686_9_gram258_checked

private def box27686_9_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram253_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_9_gram261_run0 : Option (Grid 12) := box27686_9_gram261_run0Rows.map Grid.ofRows
private theorem box27686_9_gram261_run0_eq : (box27686_9_gram253_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_9_gram261_run0 := by decide +kernel

private theorem box27686_9_gram261_run : box27686_9_gram253_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_9_gram261_run0 :=
  box27686_9_gram261_run0_eq

private def box27686_9_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram261_run0 0 0 3 7 (-23039055209433) false).map Grid.toRows)
private def box27686_9_gram261_left : Option (Grid 12) := box27686_9_gram261_leftRows.map Grid.ofRows
private theorem box27686_9_gram261_left_eq : splitChild? row27686Orientation.signs box27686_9_gram261_run0 0 0 3 7 (-23039055209433) false = box27686_9_gram261_left := by decide +kernel

private def box27686_9_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram261_run0 0 0 3 7 (-23039055209433) true).map Grid.toRows)
private def box27686_9_gram261_right : Option (Grid 12) := box27686_9_gram261_rightRows.map Grid.ofRows
private theorem box27686_9_gram261_right_eq : splitChild? row27686Orientation.signs box27686_9_gram261_run0 0 0 3 7 (-23039055209433) true = box27686_9_gram261_right := by decide +kernel

private theorem box27686_9_gram262_run : box27686_9_gram261_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram261_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram261_left

private def box27686_9_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram261_left 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram262_left : Option (Grid 12) := box27686_9_gram262_leftRows.map Grid.ofRows
private theorem box27686_9_gram262_left_eq : splitChild? row27686Orientation.signs box27686_9_gram261_left 0 0 1 10 (147137857037959) false = box27686_9_gram262_left := by decide +kernel

private def box27686_9_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram261_left 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram262_right : Option (Grid 12) := box27686_9_gram262_rightRows.map Grid.ofRows
private theorem box27686_9_gram262_right_eq : splitChild? row27686Orientation.signs box27686_9_gram261_left 0 0 1 10 (147137857037959) true = box27686_9_gram262_right := by decide +kernel

private theorem box27686_9_gram263_run : box27686_9_gram262_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram262_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram262_left

private def box27686_9_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram262_left 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram263_left : Option (Grid 12) := box27686_9_gram263_leftRows.map Grid.ofRows
private theorem box27686_9_gram263_left_eq : splitChild? row27686Orientation.signs box27686_9_gram262_left 0 0 1 7 (-100340092529788) false = box27686_9_gram263_left := by decide +kernel

private def box27686_9_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram262_left 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram263_right : Option (Grid 12) := box27686_9_gram263_rightRows.map Grid.ofRows
private theorem box27686_9_gram263_right_eq : splitChild? row27686Orientation.signs box27686_9_gram262_left 0 0 1 7 (-100340092529788) true = box27686_9_gram263_right := by decide +kernel

private def box27686_9_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram263_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_9_gram264_run0 : Option (Grid 12) := box27686_9_gram264_run0Rows.map Grid.ofRows
private theorem box27686_9_gram264_run0_eq : (box27686_9_gram263_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_9_gram264_run0 := by decide +kernel

private theorem box27686_9_gram264_run : box27686_9_gram263_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_9_gram264_run0 :=
  box27686_9_gram264_run0_eq

def box27686_9_gram264 : Tree 12 := .close 2 0x71434371
private theorem box27686_9_gram264_checked : box27686_9_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram263_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram264_run (by decide +kernel)

private def box27686_9_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram263_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_9_gram265_run0 : Option (Grid 12) := box27686_9_gram265_run0Rows.map Grid.ofRows
private theorem box27686_9_gram265_run0_eq : (box27686_9_gram263_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_9_gram265_run0 := by decide +kernel

private theorem box27686_9_gram265_run : box27686_9_gram263_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_9_gram265_run0 :=
  box27686_9_gram265_run0_eq

def box27686_9_gram265 : Tree 12 := .close 2 0x71434371
private theorem box27686_9_gram265_checked : box27686_9_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram263_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram265_run (by decide +kernel)

def box27686_9_gram263 : Tree 12 := .split 0 0x0 1 7 (-100340092529788) box27686_9_gram264 box27686_9_gram265
private theorem box27686_9_gram263_checked : box27686_9_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram262_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram263_run box27686_9_gram263_left_eq box27686_9_gram263_right_eq box27686_9_gram264_checked box27686_9_gram265_checked

private theorem box27686_9_gram266_run : box27686_9_gram262_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram262_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram262_right

private def box27686_9_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram262_right 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram266_left : Option (Grid 12) := box27686_9_gram266_leftRows.map Grid.ofRows
private theorem box27686_9_gram266_left_eq : splitChild? row27686Orientation.signs box27686_9_gram262_right 0 0 1 7 (-100340092529788) false = box27686_9_gram266_left := by decide +kernel

private def box27686_9_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram262_right 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram266_right : Option (Grid 12) := box27686_9_gram266_rightRows.map Grid.ofRows
private theorem box27686_9_gram266_right_eq : splitChild? row27686Orientation.signs box27686_9_gram262_right 0 0 1 7 (-100340092529788) true = box27686_9_gram266_right := by decide +kernel

private def box27686_9_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram266_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_9_gram267_run0 : Option (Grid 12) := box27686_9_gram267_run0Rows.map Grid.ofRows
private theorem box27686_9_gram267_run0_eq : (box27686_9_gram266_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_9_gram267_run0 := by decide +kernel

private theorem box27686_9_gram267_run : box27686_9_gram266_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_9_gram267_run0 :=
  box27686_9_gram267_run0_eq

def box27686_9_gram267 : Tree 12 := .close 2 0x71434371
private theorem box27686_9_gram267_checked : box27686_9_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram266_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram267_run (by decide +kernel)

private def box27686_9_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram266_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_9_gram268_run0 : Option (Grid 12) := box27686_9_gram268_run0Rows.map Grid.ofRows
private theorem box27686_9_gram268_run0_eq : (box27686_9_gram266_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_9_gram268_run0 := by decide +kernel

private theorem box27686_9_gram268_run : box27686_9_gram266_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_9_gram268_run0 :=
  box27686_9_gram268_run0_eq

def box27686_9_gram268 : Tree 12 := .close 2 0x71434371
private theorem box27686_9_gram268_checked : box27686_9_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram266_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram268_run (by decide +kernel)

def box27686_9_gram266 : Tree 12 := .split 0 0x0 1 7 (-100340092529788) box27686_9_gram267 box27686_9_gram268
private theorem box27686_9_gram266_checked : box27686_9_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram262_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram266_run box27686_9_gram266_left_eq box27686_9_gram266_right_eq box27686_9_gram267_checked box27686_9_gram268_checked

def box27686_9_gram262 : Tree 12 := .split 0 0x0 1 10 (147137857037959) box27686_9_gram263 box27686_9_gram266
private theorem box27686_9_gram262_checked : box27686_9_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram261_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram262_run box27686_9_gram262_left_eq box27686_9_gram262_right_eq box27686_9_gram263_checked box27686_9_gram266_checked

private def box27686_9_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram261_right.bind (run row27686Orientation.signs 8 0x8471879384939871974087a3a3717031))).map Grid.toRows)
private def box27686_9_gram269_run0 : Option (Grid 12) := box27686_9_gram269_run0Rows.map Grid.ofRows
private theorem box27686_9_gram269_run0_eq : (box27686_9_gram261_right.bind (run row27686Orientation.signs 8 0x8471879384939871974087a3a3717031)) = box27686_9_gram269_run0 := by decide +kernel

private theorem box27686_9_gram269_run : box27686_9_gram261_right.bind (run row27686Orientation.signs 8 0x8471879384939871974087a3a3717031) = box27686_9_gram269_run0 :=
  box27686_9_gram269_run0_eq

private def box27686_9_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram269_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram269_left : Option (Grid 12) := box27686_9_gram269_leftRows.map Grid.ofRows
private theorem box27686_9_gram269_left_eq : splitChild? row27686Orientation.signs box27686_9_gram269_run0 0 0 1 10 (147137857037959) false = box27686_9_gram269_left := by decide +kernel

private def box27686_9_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram269_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram269_right : Option (Grid 12) := box27686_9_gram269_rightRows.map Grid.ofRows
private theorem box27686_9_gram269_right_eq : splitChild? row27686Orientation.signs box27686_9_gram269_run0 0 0 1 10 (147137857037959) true = box27686_9_gram269_right := by decide +kernel

private def box27686_9_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram269_left.bind (run row27686Orientation.signs 6 0xa940984080a3a041a471a051))).map Grid.toRows)
private def box27686_9_gram270_run0 : Option (Grid 12) := box27686_9_gram270_run0Rows.map Grid.ofRows
private theorem box27686_9_gram270_run0_eq : (box27686_9_gram269_left.bind (run row27686Orientation.signs 6 0xa940984080a3a041a471a051)) = box27686_9_gram270_run0 := by decide +kernel

private theorem box27686_9_gram270_run : box27686_9_gram269_left.bind (run row27686Orientation.signs 6 0xa940984080a3a041a471a051) = box27686_9_gram270_run0 :=
  box27686_9_gram270_run0_eq

private def box27686_9_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram270_run0 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram270_left : Option (Grid 12) := box27686_9_gram270_leftRows.map Grid.ofRows
private theorem box27686_9_gram270_left_eq : splitChild? row27686Orientation.signs box27686_9_gram270_run0 0 0 1 7 (-100340092529788) false = box27686_9_gram270_left := by decide +kernel

private def box27686_9_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram270_run0 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram270_right : Option (Grid 12) := box27686_9_gram270_rightRows.map Grid.ofRows
private theorem box27686_9_gram270_right_eq : splitChild? row27686Orientation.signs box27686_9_gram270_run0 0 0 1 7 (-100340092529788) true = box27686_9_gram270_right := by decide +kernel

private def box27686_9_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram270_left.bind (run row27686Orientation.signs 17 0xa983a371a94073a8a387a09487a38793a9839873a341a041974087a3a471a3717031))).map Grid.toRows)
private def box27686_9_gram271_run0 : Option (Grid 12) := box27686_9_gram271_run0Rows.map Grid.ofRows
private theorem box27686_9_gram271_run0_eq : (box27686_9_gram270_left.bind (run row27686Orientation.signs 17 0xa983a371a94073a8a387a09487a38793a9839873a341a041974087a3a471a3717031)) = box27686_9_gram271_run0 := by decide +kernel

private theorem box27686_9_gram271_run : box27686_9_gram270_left.bind (run row27686Orientation.signs 17 0xa983a371a94073a8a387a09487a38793a9839873a341a041974087a3a471a3717031) = box27686_9_gram271_run0 :=
  box27686_9_gram271_run0_eq

def box27686_9_gram271 : Tree 12 := .close 17 0xa983a371a94073a8a387a09487a38793a9839873a341a041974087a3a471a3717031
private theorem box27686_9_gram271_checked : box27686_9_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram270_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram271_run (by decide +kernel)

private def box27686_9_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram270_right.bind (run row27686Orientation.signs 32 0xb7a3ba73b753b732b781b3a9b398b198b2658793b1939873b5735273917381735371a94097409140b398b79487a390a38793a983b7839873a0518741a341a0415041503140313270974097a387a390a38493a98375a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_9_gram272_run0 : Option (Grid 12) := box27686_9_gram272_run0Rows.map Grid.ofRows
private theorem box27686_9_gram272_run0_eq : (box27686_9_gram270_right.bind (run row27686Orientation.signs 32 0xb7a3ba73b753b732b781b3a9b398b198b2658793b1939873b5735273917381735371a94097409140b398b79487a390a38793a983b7839873a0518741a341a0415041503140313270974097a387a390a38493a98375a154a1a471a371537143717031)) = box27686_9_gram272_run0 := by decide +kernel

private def box27686_9_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram272_run0.bind (run row27686Orientation.signs 17 0xb7a3ba73b753b732b781b3a9b398b198b2658793b1939873b5735273917381735371))).map Grid.toRows)
private def box27686_9_gram272_run32 : Option (Grid 12) := box27686_9_gram272_run32Rows.map Grid.ofRows
private theorem box27686_9_gram272_run32_eq : (box27686_9_gram272_run0.bind (run row27686Orientation.signs 17 0xb7a3ba73b753b732b781b3a9b398b198b2658793b1939873b5735273917381735371)) = box27686_9_gram272_run32 := by decide +kernel

private theorem box27686_9_gram272_run : box27686_9_gram270_right.bind (run row27686Orientation.signs 49 0xb7a3ba73b753b732b781b3a9b398b198b2658793b1939873b5735273917381735371a94097409140b398b79487a390a38793a983b7839873a0518741a341a0415041503140313270974097a387a390a38493a98375a154a1a471a371537143717031) = box27686_9_gram272_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb7a3ba73b753b732b781b3a9b398b198b2658793b1939873b5735273917381735371a94097409140b398b79487a390a38793a983b7839873a0518741a341a0415041503140313270974097a387a390a38493a98375a154a1a471a371537143717031 box27686_9_gram272_run0_eq (box27686_9_gram272_run32_eq)

def box27686_9_gram272 : Tree 12 := .close 49 0xb7a3ba73b753b732b781b3a9b398b198b2658793b1939873b5735273917381735371a94097409140b398b79487a390a38793a983b7839873a0518741a341a0415041503140313270974097a387a390a38493a98375a154a1a471a371537143717031
private theorem box27686_9_gram272_checked : box27686_9_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram270_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram272_run (by decide +kernel)

def box27686_9_gram270 : Tree 12 := .split 6 0xa940984080a3a041a471a051 1 7 (-100340092529788) box27686_9_gram271 box27686_9_gram272
private theorem box27686_9_gram270_checked : box27686_9_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram269_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram270_run box27686_9_gram270_left_eq box27686_9_gram270_right_eq box27686_9_gram271_checked box27686_9_gram272_checked

private def box27686_9_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram269_right.bind (run row27686Orientation.signs 10 0xb398987384939783984087a380a375a1a371a041))).map Grid.toRows)
private def box27686_9_gram273_run0 : Option (Grid 12) := box27686_9_gram273_run0Rows.map Grid.ofRows
private theorem box27686_9_gram273_run0_eq : (box27686_9_gram269_right.bind (run row27686Orientation.signs 10 0xb398987384939783984087a380a375a1a371a041)) = box27686_9_gram273_run0 := by decide +kernel

private theorem box27686_9_gram273_run : box27686_9_gram269_right.bind (run row27686Orientation.signs 10 0xb398987384939783984087a380a375a1a371a041) = box27686_9_gram273_run0 :=
  box27686_9_gram273_run0_eq

private def box27686_9_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram273_run0 0 0 1 7 (-100340092529788) false).map Grid.toRows)
private def box27686_9_gram273_left : Option (Grid 12) := box27686_9_gram273_leftRows.map Grid.ofRows
private theorem box27686_9_gram273_left_eq : splitChild? row27686Orientation.signs box27686_9_gram273_run0 0 0 1 7 (-100340092529788) false = box27686_9_gram273_left := by decide +kernel

private def box27686_9_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram273_run0 0 0 1 7 (-100340092529788) true).map Grid.toRows)
private def box27686_9_gram273_right : Option (Grid 12) := box27686_9_gram273_rightRows.map Grid.ofRows
private theorem box27686_9_gram273_right_eq : splitChild? row27686Orientation.signs box27686_9_gram273_run0 0 0 1 7 (-100340092529788) true = box27686_9_gram273_right := by decide +kernel

private def box27686_9_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram273_left.bind (run row27686Orientation.signs 32 0x10535372507252b6b2a3ba83b57352735371b398b79475a3b78397839873a2735371874150413270974087a384939083807375a154a1a471a371437187417031))).map Grid.toRows)
private def box27686_9_gram274_run0 : Option (Grid 12) := box27686_9_gram274_run0Rows.map Grid.ofRows
private theorem box27686_9_gram274_run0_eq : (box27686_9_gram273_left.bind (run row27686Orientation.signs 32 0x10535372507252b6b2a3ba83b57352735371b398b79475a3b78397839873a2735371874150413270974087a384939083807375a154a1a471a371437187417031)) = box27686_9_gram274_run0 := by decide +kernel

private theorem box27686_9_gram274_run : box27686_9_gram273_left.bind (run row27686Orientation.signs 32 0x10535372507252b6b2a3ba83b57352735371b398b79475a3b78397839873a2735371874150413270974087a384939083807375a154a1a471a371437187417031) = box27686_9_gram274_run0 :=
  box27686_9_gram274_run0_eq

def box27686_9_gram274 : Tree 12 := .close 32 0x10535372507252b6b2a3ba83b57352735371b398b79475a3b78397839873a2735371874150413270974087a384939083807375a154a1a471a371437187417031
private theorem box27686_9_gram274_checked : box27686_9_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram273_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram274_run (by decide +kernel)

private def box27686_9_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram273_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b3a2b792ba3232a0b398b265b79492a39873b573a273973132a0a94097409140b398b794b783928390839873a2735273a0518741a0418041504197315031403132709740914087a375a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_9_gram275_run0 : Option (Grid 12) := box27686_9_gram275_run0Rows.map Grid.ofRows
private theorem box27686_9_gram275_run0_eq : (box27686_9_gram273_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a2735273b3a2b792ba3232a0b398b265b79492a39873b573a273973132a0a94097409140b398b794b783928390839873a2735273a0518741a0418041504197315031403132709740914087a375a154a1a471a371537143717031)) = box27686_9_gram275_run0 := by decide +kernel

private def box27686_9_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram275_run0.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273b3a2b792ba3232a0b398b265b79492a39873b573a273))).map Grid.toRows)
private def box27686_9_gram275_run32 : Option (Grid 12) := box27686_9_gram275_run32Rows.map Grid.ofRows
private theorem box27686_9_gram275_run32_eq : (box27686_9_gram275_run0.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273b3a2b792ba3232a0b398b265b79492a39873b573a273)) = box27686_9_gram275_run32 := by decide +kernel

private theorem box27686_9_gram275_run : box27686_9_gram273_right.bind (run row27686Orientation.signs 48 0x52b6b2a3b573a2735273b3a2b792ba3232a0b398b265b79492a39873b573a273973132a0a94097409140b398b794b783928390839873a2735273a0518741a0418041504197315031403132709740914087a375a154a1a471a371537143717031) = box27686_9_gram275_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x52b6b2a3b573a2735273b3a2b792ba3232a0b398b265b79492a39873b573a273973132a0a94097409140b398b794b783928390839873a2735273a0518741a0418041504197315031403132709740914087a375a154a1a471a371537143717031 box27686_9_gram275_run0_eq (box27686_9_gram275_run32_eq)

def box27686_9_gram275 : Tree 12 := .close 48 0x52b6b2a3b573a2735273b3a2b792ba3232a0b398b265b79492a39873b573a273973132a0a94097409140b398b794b783928390839873a2735273a0518741a0418041504197315031403132709740914087a375a154a1a471a371537143717031
private theorem box27686_9_gram275_checked : box27686_9_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram273_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram275_run (by decide +kernel)

def box27686_9_gram273 : Tree 12 := .split 10 0xb398987384939783984087a380a375a1a371a041 1 7 (-100340092529788) box27686_9_gram274 box27686_9_gram275
private theorem box27686_9_gram273_checked : box27686_9_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram269_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram273_run box27686_9_gram273_left_eq box27686_9_gram273_right_eq box27686_9_gram274_checked box27686_9_gram275_checked

def box27686_9_gram269 : Tree 12 := .split 8 0x8471879384939871974087a3a3717031 1 10 (147137857037959) box27686_9_gram270 box27686_9_gram273
private theorem box27686_9_gram269_checked : box27686_9_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram261_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram269_run box27686_9_gram269_left_eq box27686_9_gram269_right_eq box27686_9_gram270_checked box27686_9_gram273_checked

def box27686_9_gram261 : Tree 12 := .split 1 0xa471 3 7 (-23039055209433) box27686_9_gram262 box27686_9_gram269
private theorem box27686_9_gram261_checked : box27686_9_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram253_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram261_run box27686_9_gram261_left_eq box27686_9_gram261_right_eq box27686_9_gram262_checked box27686_9_gram269_checked

def box27686_9_gram253 : Tree 12 := .split 5 0x9741a931403191434371 1 10 (135438415910916) box27686_9_gram254 box27686_9_gram261
private theorem box27686_9_gram253_checked : box27686_9_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram252_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram253_run box27686_9_gram253_left_eq box27686_9_gram253_right_eq box27686_9_gram254_checked box27686_9_gram261_checked

private def box27686_9_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram252_right.bind (run row27686Orientation.signs 17 0x5031914092302130321021735371a9419541843140313270213075a1a47143717031))).map Grid.toRows)
private def box27686_9_gram276_run0 : Option (Grid 12) := box27686_9_gram276_run0Rows.map Grid.ofRows
private theorem box27686_9_gram276_run0_eq : (box27686_9_gram252_right.bind (run row27686Orientation.signs 17 0x5031914092302130321021735371a9419541843140313270213075a1a47143717031)) = box27686_9_gram276_run0 := by decide +kernel

private theorem box27686_9_gram276_run : box27686_9_gram252_right.bind (run row27686Orientation.signs 17 0x5031914092302130321021735371a9419541843140313270213075a1a47143717031) = box27686_9_gram276_run0 :=
  box27686_9_gram276_run0_eq

private def box27686_9_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram276_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram276_left : Option (Grid 12) := box27686_9_gram276_leftRows.map Grid.ofRows
private theorem box27686_9_gram276_left_eq : splitChild? row27686Orientation.signs box27686_9_gram276_run0 0 0 1 10 (135438415910916) false = box27686_9_gram276_left := by decide +kernel

private def box27686_9_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram276_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram276_right : Option (Grid 12) := box27686_9_gram276_rightRows.map Grid.ofRows
private theorem box27686_9_gram276_right_eq : splitChild? row27686Orientation.signs box27686_9_gram276_run0 0 0 1 10 (135438415910916) true = box27686_9_gram276_right := by decide +kernel

private def box27686_9_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram276_left.bind (run row27686Orientation.signs 13 0x632032102173605250415273537121303210217375a121303210))).map Grid.toRows)
private def box27686_9_gram277_run0 : Option (Grid 12) := box27686_9_gram277_run0Rows.map Grid.ofRows
private theorem box27686_9_gram277_run0_eq : (box27686_9_gram276_left.bind (run row27686Orientation.signs 13 0x632032102173605250415273537121303210217375a121303210)) = box27686_9_gram277_run0 := by decide +kernel

private theorem box27686_9_gram277_run : box27686_9_gram276_left.bind (run row27686Orientation.signs 13 0x632032102173605250415273537121303210217375a121303210) = box27686_9_gram277_run0 :=
  box27686_9_gram277_run0_eq

private def box27686_9_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram277_run0 0 0 3 7 (-23039055209433) false).map Grid.toRows)
private def box27686_9_gram277_left : Option (Grid 12) := box27686_9_gram277_leftRows.map Grid.ofRows
private theorem box27686_9_gram277_left_eq : splitChild? row27686Orientation.signs box27686_9_gram277_run0 0 0 3 7 (-23039055209433) false = box27686_9_gram277_left := by decide +kernel

private def box27686_9_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram277_run0 0 0 3 7 (-23039055209433) true).map Grid.toRows)
private def box27686_9_gram277_right : Option (Grid 12) := box27686_9_gram277_rightRows.map Grid.ofRows
private theorem box27686_9_gram277_right_eq : splitChild? row27686Orientation.signs box27686_9_gram277_run0 0 0 3 7 (-23039055209433) true = box27686_9_gram277_right := by decide +kernel

private def box27686_9_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram277_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a2732173a621321061a521736352a62121303210a27352732130321021739140213032102173615240312130321075a3527321739143a37153714371))).map Grid.toRows)
private def box27686_9_gram278_run0 : Option (Grid 12) := box27686_9_gram278_run0Rows.map Grid.ofRows
private theorem box27686_9_gram278_run0_eq : (box27686_9_gram277_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a2732173a621321061a521736352a62121303210a27352732130321021739140213032102173615240312130321075a3527321739143a37153714371)) = box27686_9_gram278_run0 := by decide +kernel

private def box27686_9_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram278_run0.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_9_gram278_run32 : Option (Grid 12) := box27686_9_gram278_run32Rows.map Grid.ofRows
private theorem box27686_9_gram278_run32_eq : (box27686_9_gram278_run0.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_9_gram278_run32 := by decide +kernel

private theorem box27686_9_gram278_run : box27686_9_gram277_left.bind (run row27686Orientation.signs 33 0x61a5a62161a5a2732173a621321061a521736352a62121303210a27352732130321021739140213032102173615240312130321075a3527321739143a37153714371) = box27686_9_gram278_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61a5a62161a5a2732173a621321061a521736352a62121303210a27352732130321021739140213032102173615240312130321075a3527321739143a37153714371 box27686_9_gram278_run0_eq (box27686_9_gram278_run32_eq)

private def box27686_9_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram278_run32 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram278_left : Option (Grid 12) := box27686_9_gram278_leftRows.map Grid.ofRows
private theorem box27686_9_gram278_left_eq : splitChild? row27686Orientation.signs box27686_9_gram278_run32 0 0 1 7 (-76941210275702) false = box27686_9_gram278_left := by decide +kernel

private def box27686_9_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram278_run32 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram278_right : Option (Grid 12) := box27686_9_gram278_rightRows.map Grid.ofRows
private theorem box27686_9_gram278_right_eq : splitChild? row27686Orientation.signs box27686_9_gram278_run32 0 0 1 7 (-76941210275702) true = box27686_9_gram278_right := by decide +kernel

private def box27686_9_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram278_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_9_gram279_run0 : Option (Grid 12) := box27686_9_gram279_run0Rows.map Grid.ofRows
private theorem box27686_9_gram279_run0_eq : (box27686_9_gram278_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_9_gram279_run0 := by decide +kernel

private theorem box27686_9_gram279_run : box27686_9_gram278_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_9_gram279_run0 :=
  box27686_9_gram279_run0_eq

def box27686_9_gram279 : Tree 12 := .close 1 0x3174
private theorem box27686_9_gram279_checked : box27686_9_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram278_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram279_run (by decide +kernel)

private def box27686_9_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram278_right.bind (run row27686Orientation.signs 26 0x7691967176216190974091402130321061a59174907421737653974360727632703243719741734197317031a621632121303210))).map Grid.toRows)
private def box27686_9_gram280_run0 : Option (Grid 12) := box27686_9_gram280_run0Rows.map Grid.ofRows
private theorem box27686_9_gram280_run0_eq : (box27686_9_gram278_right.bind (run row27686Orientation.signs 26 0x7691967176216190974091402130321061a59174907421737653974360727632703243719741734197317031a621632121303210)) = box27686_9_gram280_run0 := by decide +kernel

private theorem box27686_9_gram280_run : box27686_9_gram278_right.bind (run row27686Orientation.signs 26 0x7691967176216190974091402130321061a59174907421737653974360727632703243719741734197317031a621632121303210) = box27686_9_gram280_run0 :=
  box27686_9_gram280_run0_eq

def box27686_9_gram280 : Tree 12 := .close 26 0x7691967176216190974091402130321061a59174907421737653974360727632703243719741734197317031a621632121303210
private theorem box27686_9_gram280_checked : box27686_9_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram278_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram280_run (by decide +kernel)

def box27686_9_gram278 : Tree 12 := .split 33 0x61a5a62161a5a2732173a621321061a521736352a62121303210a27352732130321021739140213032102173615240312130321075a3527321739143a37153714371 1 7 (-76941210275702) box27686_9_gram279 box27686_9_gram280
private theorem box27686_9_gram278_checked : box27686_9_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram277_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram278_run box27686_9_gram278_left_eq box27686_9_gram278_right_eq box27686_9_gram279_checked box27686_9_gram280_checked

private def box27686_9_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram277_right.bind (run row27686Orientation.signs 32 0x61a5a27321737653a62163212130321061a52173a6212130321061a5a2732173a6212130321061a52173a6212130321061a5a2732173a6212130321061a5a2732173a62121303210a27321733210217361522130321087a352732173a371))).map Grid.toRows)
private def box27686_9_gram281_run0 : Option (Grid 12) := box27686_9_gram281_run0Rows.map Grid.ofRows
private theorem box27686_9_gram281_run0_eq : (box27686_9_gram277_right.bind (run row27686Orientation.signs 32 0x61a5a27321737653a62163212130321061a52173a6212130321061a5a2732173a6212130321061a52173a6212130321061a5a2732173a6212130321061a5a2732173a62121303210a27321733210217361522130321087a352732173a371)) = box27686_9_gram281_run0 := by decide +kernel

private def box27686_9_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram281_run0.bind (run row27686Orientation.signs 15 0x61a5a27321737653a62163212130321061a52173a6212130321061a5a273))).map Grid.toRows)
private def box27686_9_gram281_run32 : Option (Grid 12) := box27686_9_gram281_run32Rows.map Grid.ofRows
private theorem box27686_9_gram281_run32_eq : (box27686_9_gram281_run0.bind (run row27686Orientation.signs 15 0x61a5a27321737653a62163212130321061a52173a6212130321061a5a273)) = box27686_9_gram281_run32 := by decide +kernel

private theorem box27686_9_gram281_run : box27686_9_gram277_right.bind (run row27686Orientation.signs 47 0x61a5a27321737653a62163212130321061a52173a6212130321061a5a2732173a6212130321061a52173a6212130321061a5a2732173a6212130321061a5a2732173a62121303210a27321733210217361522130321087a352732173a371) = box27686_9_gram281_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x61a5a27321737653a62163212130321061a52173a6212130321061a5a2732173a6212130321061a52173a6212130321061a5a2732173a6212130321061a5a2732173a62121303210a27321733210217361522130321087a352732173a371 box27686_9_gram281_run0_eq (box27686_9_gram281_run32_eq)

private def box27686_9_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram281_run32 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram281_left : Option (Grid 12) := box27686_9_gram281_leftRows.map Grid.ofRows
private theorem box27686_9_gram281_left_eq : splitChild? row27686Orientation.signs box27686_9_gram281_run32 0 0 1 7 (-76941210275702) false = box27686_9_gram281_left := by decide +kernel

private def box27686_9_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram281_run32 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram281_right : Option (Grid 12) := box27686_9_gram281_rightRows.map Grid.ofRows
private theorem box27686_9_gram281_right_eq : splitChild? row27686Orientation.signs box27686_9_gram281_run32 0 0 1 7 (-76941210275702) true = box27686_9_gram281_right := by decide +kernel

private def box27686_9_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram281_left.bind (run row27686Orientation.signs 29 0x8691968186b996b898738621984097408230961061a584938273807390438091974198314031a621602161a587a3a2739143a37143717031a621))).map Grid.toRows)
private def box27686_9_gram282_run0 : Option (Grid 12) := box27686_9_gram282_run0Rows.map Grid.ofRows
private theorem box27686_9_gram282_run0_eq : (box27686_9_gram281_left.bind (run row27686Orientation.signs 29 0x8691968186b996b898738621984097408230961061a584938273807390438091974198314031a621602161a587a3a2739143a37143717031a621)) = box27686_9_gram282_run0 := by decide +kernel

private theorem box27686_9_gram282_run : box27686_9_gram281_left.bind (run row27686Orientation.signs 29 0x8691968186b996b898738621984097408230961061a584938273807390438091974198314031a621602161a587a3a2739143a37143717031a621) = box27686_9_gram282_run0 :=
  box27686_9_gram282_run0_eq

def box27686_9_gram282 : Tree 12 := .close 29 0x8691968186b996b898738621984097408230961061a584938273807390438091974198314031a621602161a587a3a2739143a37143717031a621
private theorem box27686_9_gram282_checked : box27686_9_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram281_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram282_run (by decide +kernel)

private def box27686_9_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram281_right.bind (run row27686Orientation.signs 32 0x96316321619091602130321063b996b8b39898b661a5a693a9832173607270329671974197318621762163216021a9409840914082302130321061a5849382732173a0738073904376a2763270328091847198314031a62163212130321061a587a38473a2732173914387a1a471a371637143717031a62121303210))).map Grid.toRows)
private def box27686_9_gram283_run0 : Option (Grid 12) := box27686_9_gram283_run0Rows.map Grid.ofRows
private theorem box27686_9_gram283_run0_eq : (box27686_9_gram281_right.bind (run row27686Orientation.signs 32 0x96316321619091602130321063b996b8b39898b661a5a693a9832173607270329671974197318621762163216021a9409840914082302130321061a5849382732173a0738073904376a2763270328091847198314031a62163212130321061a587a38473a2732173914387a1a471a371637143717031a62121303210)) = box27686_9_gram283_run0 := by decide +kernel

private def box27686_9_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram283_run0.bind (run row27686Orientation.signs 30 0x96316321619091602130321063b996b8b39898b661a5a693a9832173607270329671974197318621762163216021a9409840914082302130321061a5))).map Grid.toRows)
private def box27686_9_gram283_run32 : Option (Grid 12) := box27686_9_gram283_run32Rows.map Grid.ofRows
private theorem box27686_9_gram283_run32_eq : (box27686_9_gram283_run0.bind (run row27686Orientation.signs 30 0x96316321619091602130321063b996b8b39898b661a5a693a9832173607270329671974197318621762163216021a9409840914082302130321061a5)) = box27686_9_gram283_run32 := by decide +kernel

private theorem box27686_9_gram283_run : box27686_9_gram281_right.bind (run row27686Orientation.signs 62 0x96316321619091602130321063b996b8b39898b661a5a693a9832173607270329671974197318621762163216021a9409840914082302130321061a5849382732173a0738073904376a2763270328091847198314031a62163212130321061a587a38473a2732173914387a1a471a371637143717031a62121303210) = box27686_9_gram283_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x96316321619091602130321063b996b8b39898b661a5a693a9832173607270329671974197318621762163216021a9409840914082302130321061a5849382732173a0738073904376a2763270328091847198314031a62163212130321061a587a38473a2732173914387a1a471a371637143717031a62121303210 box27686_9_gram283_run0_eq (box27686_9_gram283_run32_eq)

def box27686_9_gram283 : Tree 12 := .close 62 0x96316321619091602130321063b996b8b39898b661a5a693a9832173607270329671974197318621762163216021a9409840914082302130321061a5849382732173a0738073904376a2763270328091847198314031a62163212130321061a587a38473a2732173914387a1a471a371637143717031a62121303210
private theorem box27686_9_gram283_checked : box27686_9_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram281_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram283_run (by decide +kernel)

def box27686_9_gram281 : Tree 12 := .split 47 0x61a5a27321737653a62163212130321061a52173a6212130321061a5a2732173a6212130321061a52173a6212130321061a5a2732173a6212130321061a5a2732173a62121303210a27321733210217361522130321087a352732173a371 1 7 (-76941210275702) box27686_9_gram282 box27686_9_gram283
private theorem box27686_9_gram281_checked : box27686_9_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram277_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram281_run box27686_9_gram281_left_eq box27686_9_gram281_right_eq box27686_9_gram282_checked box27686_9_gram283_checked

def box27686_9_gram277 : Tree 12 := .split 13 0x632032102173605250415273537121303210217375a121303210 3 7 (-23039055209433) box27686_9_gram278 box27686_9_gram281
private theorem box27686_9_gram277_checked : box27686_9_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram276_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram277_run box27686_9_gram277_left_eq box27686_9_gram277_right_eq box27686_9_gram278_checked box27686_9_gram281_checked

private def box27686_9_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram276_right.bind (run row27686Orientation.signs 27 0x527332102173213032102173213032102173615221306320321052732173605253715041213032105273217387a175a1a47121303210))).map Grid.toRows)
private def box27686_9_gram284_run0 : Option (Grid 12) := box27686_9_gram284_run0Rows.map Grid.ofRows
private theorem box27686_9_gram284_run0_eq : (box27686_9_gram276_right.bind (run row27686Orientation.signs 27 0x527332102173213032102173213032102173615221306320321052732173605253715041213032105273217387a175a1a47121303210)) = box27686_9_gram284_run0 := by decide +kernel

private theorem box27686_9_gram284_run : box27686_9_gram276_right.bind (run row27686Orientation.signs 27 0x527332102173213032102173213032102173615221306320321052732173605253715041213032105273217387a175a1a47121303210) = box27686_9_gram284_run0 :=
  box27686_9_gram284_run0_eq

private def box27686_9_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram284_run0 0 0 3 7 (-23039055209433) false).map Grid.toRows)
private def box27686_9_gram284_left : Option (Grid 12) := box27686_9_gram284_leftRows.map Grid.ofRows
private theorem box27686_9_gram284_left_eq : splitChild? row27686Orientation.signs box27686_9_gram284_run0 0 0 3 7 (-23039055209433) false = box27686_9_gram284_left := by decide +kernel

private def box27686_9_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram284_run0 0 0 3 7 (-23039055209433) true).map Grid.toRows)
private def box27686_9_gram284_right : Option (Grid 12) := box27686_9_gram284_rightRows.map Grid.ofRows
private theorem box27686_9_gram284_right_eq : splitChild? row27686Orientation.signs box27686_9_gram284_run0 0 0 3 7 (-23039055209433) true = box27686_9_gram284_right := by decide +kernel

private def box27686_9_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram284_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686216321961086b996b898b661a5a62186216021984021309610321061a58493a2738273217380736052703280915031a62198402130321061a58493a27352732173807384715371983184314031a6212130321061a587a375a3a27321735073a653914363527032a37153714371))).map Grid.toRows)
private def box27686_9_gram285_run0 : Option (Grid 12) := box27686_9_gram285_run0Rows.map Grid.ofRows
private theorem box27686_9_gram285_run0_eq : (box27686_9_gram284_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686216321961086b996b898b661a5a62186216021984021309610321061a58493a2738273217380736052703280915031a62198402130321061a58493a27352732173807384715371983184314031a6212130321061a587a375a3a27321735073a653914363527032a37153714371)) = box27686_9_gram285_run0 := by decide +kernel

private def box27686_9_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram285_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b686216321961086b996b898b661a5a62186216021984021309610321061a58493a273827321738073605270328091))).map Grid.toRows)
private def box27686_9_gram285_run32 : Option (Grid 12) := box27686_9_gram285_run32Rows.map Grid.ofRows
private theorem box27686_9_gram285_run32_eq : (box27686_9_gram285_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b686216321961086b996b898b661a5a62186216021984021309610321061a58493a273827321738073605270328091)) = box27686_9_gram285_run32 := by decide +kernel

private theorem box27686_9_gram285_run : box27686_9_gram284_left.bind (run row27686Orientation.signs 59 0x63b996b8b39898b686216321961086b996b898b661a5a62186216021984021309610321061a58493a2738273217380736052703280915031a62198402130321061a58493a27352732173807384715371983184314031a6212130321061a587a375a3a27321735073a653914363527032a37153714371) = box27686_9_gram285_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63b996b8b39898b686216321961086b996b898b661a5a62186216021984021309610321061a58493a2738273217380736052703280915031a62198402130321061a58493a27352732173807384715371983184314031a6212130321061a587a375a3a27321735073a653914363527032a37153714371 box27686_9_gram285_run0_eq (box27686_9_gram285_run32_eq)

def box27686_9_gram285 : Tree 12 := .close 59 0x63b996b8b39898b686216321961086b996b898b661a5a62186216021984021309610321061a58493a2738273217380736052703280915031a62198402130321061a58493a27352732173807384715371983184314031a6212130321061a587a375a3a27321735073a653914363527032a37153714371
private theorem box27686_9_gram285_checked : box27686_9_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram284_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram285_run (by decide +kernel)

private def box27686_9_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram284_right.bind (run row27686Orientation.signs 31 0x61a5217376a27032a051a6212130321061a5a273a6212130321061a5217350737032a6212130321061a5a621a2732130321087a375a32173a073a3717031))).map Grid.toRows)
private def box27686_9_gram286_run0 : Option (Grid 12) := box27686_9_gram286_run0Rows.map Grid.ofRows
private theorem box27686_9_gram286_run0_eq : (box27686_9_gram284_right.bind (run row27686Orientation.signs 31 0x61a5217376a27032a051a6212130321061a5a273a6212130321061a5217350737032a6212130321061a5a621a2732130321087a375a32173a073a3717031)) = box27686_9_gram286_run0 := by decide +kernel

private theorem box27686_9_gram286_run : box27686_9_gram284_right.bind (run row27686Orientation.signs 31 0x61a5217376a27032a051a6212130321061a5a273a6212130321061a5217350737032a6212130321061a5a621a2732130321087a375a32173a073a3717031) = box27686_9_gram286_run0 :=
  box27686_9_gram286_run0_eq

private def box27686_9_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram286_run0 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram286_left : Option (Grid 12) := box27686_9_gram286_leftRows.map Grid.ofRows
private theorem box27686_9_gram286_left_eq : splitChild? row27686Orientation.signs box27686_9_gram286_run0 0 0 1 7 (-76941210275702) false = box27686_9_gram286_left := by decide +kernel

private def box27686_9_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram286_run0 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram286_right : Option (Grid 12) := box27686_9_gram286_rightRows.map Grid.ofRows
private theorem box27686_9_gram286_right_eq : splitChild? row27686Orientation.signs box27686_9_gram286_run0 0 0 1 7 (-76941210275702) true = box27686_9_gram286_right := by decide +kernel

private def box27686_9_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram286_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69873862163219740961086b998b661a590436052974150314031a6218621984096108493a27382735273807398539543914375a1857184715471a37163715371437170316021))).map Grid.toRows)
private def box27686_9_gram287_run0 : Option (Grid 12) := box27686_9_gram287_run0Rows.map Grid.ofRows
private theorem box27686_9_gram287_run0_eq : (box27686_9_gram286_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69873862163219740961086b998b661a590436052974150314031a6218621984096108493a27382735273807398539543914375a1857184715471a37163715371437170316021)) = box27686_9_gram287_run0 := by decide +kernel

private def box27686_9_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram287_run0.bind (run row27686Orientation.signs 6 0x63b8b39898b6987386216321))).map Grid.toRows)
private def box27686_9_gram287_run32 : Option (Grid 12) := box27686_9_gram287_run32Rows.map Grid.ofRows
private theorem box27686_9_gram287_run32_eq : (box27686_9_gram287_run0.bind (run row27686Orientation.signs 6 0x63b8b39898b6987386216321)) = box27686_9_gram287_run32 := by decide +kernel

private theorem box27686_9_gram287_run : box27686_9_gram286_left.bind (run row27686Orientation.signs 38 0x63b8b39898b69873862163219740961086b998b661a590436052974150314031a6218621984096108493a27382735273807398539543914375a1857184715471a37163715371437170316021) = box27686_9_gram287_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b8b39898b69873862163219740961086b998b661a590436052974150314031a6218621984096108493a27382735273807398539543914375a1857184715471a37163715371437170316021 box27686_9_gram287_run0_eq (box27686_9_gram287_run32_eq)

def box27686_9_gram287 : Tree 12 := .close 38 0x63b8b39898b69873862163219740961086b998b661a590436052974150314031a6218621984096108493a27382735273807398539543914375a1857184715471a37163715371437170316021
private theorem box27686_9_gram287_checked : box27686_9_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram286_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram287_run (by decide +kernel)

private def box27686_9_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram286_right.bind (run row27686Orientation.signs 32 0x632161902130321063b996b8b39898b686a561a5a69385732173a95398539543904360729562763296715471974140317621a940213032106375617587a375a392a352a3a9838573a27352732173a0739143763287a175a1a471a371637153714371973170317621a94021303210))).map Grid.toRows)
private def box27686_9_gram288_run0 : Option (Grid 12) := box27686_9_gram288_run0Rows.map Grid.ofRows
private theorem box27686_9_gram288_run0_eq : (box27686_9_gram286_right.bind (run row27686Orientation.signs 32 0x632161902130321063b996b8b39898b686a561a5a69385732173a95398539543904360729562763296715471974140317621a940213032106375617587a375a392a352a3a9838573a27352732173a0739143763287a175a1a471a371637153714371973170317621a94021303210)) = box27686_9_gram288_run0 := by decide +kernel

private def box27686_9_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram288_run0.bind (run row27686Orientation.signs 23 0x632161902130321063b996b8b39898b686a561a5a69385732173a953985395439043607295627632967154719741))).map Grid.toRows)
private def box27686_9_gram288_run32 : Option (Grid 12) := box27686_9_gram288_run32Rows.map Grid.ofRows
private theorem box27686_9_gram288_run32_eq : (box27686_9_gram288_run0.bind (run row27686Orientation.signs 23 0x632161902130321063b996b8b39898b686a561a5a69385732173a953985395439043607295627632967154719741)) = box27686_9_gram288_run32 := by decide +kernel

private theorem box27686_9_gram288_run : box27686_9_gram286_right.bind (run row27686Orientation.signs 55 0x632161902130321063b996b8b39898b686a561a5a69385732173a95398539543904360729562763296715471974140317621a940213032106375617587a375a392a352a3a9838573a27352732173a0739143763287a175a1a471a371637153714371973170317621a94021303210) = box27686_9_gram288_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x632161902130321063b996b8b39898b686a561a5a69385732173a95398539543904360729562763296715471974140317621a940213032106375617587a375a392a352a3a9838573a27352732173a0739143763287a175a1a471a371637153714371973170317621a94021303210 box27686_9_gram288_run0_eq (box27686_9_gram288_run32_eq)

def box27686_9_gram288 : Tree 12 := .close 55 0x632161902130321063b996b8b39898b686a561a5a69385732173a95398539543904360729562763296715471974140317621a940213032106375617587a375a392a352a3a9838573a27352732173a0739143763287a175a1a471a371637153714371973170317621a94021303210
private theorem box27686_9_gram288_checked : box27686_9_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram286_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram288_run (by decide +kernel)

def box27686_9_gram286 : Tree 12 := .split 31 0x61a5217376a27032a051a6212130321061a5a273a6212130321061a5217350737032a6212130321061a5a621a2732130321087a375a32173a073a3717031 1 7 (-76941210275702) box27686_9_gram287 box27686_9_gram288
private theorem box27686_9_gram286_checked : box27686_9_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram284_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram286_run box27686_9_gram286_left_eq box27686_9_gram286_right_eq box27686_9_gram287_checked box27686_9_gram288_checked

def box27686_9_gram284 : Tree 12 := .split 27 0x527332102173213032102173213032102173615221306320321052732173605253715041213032105273217387a175a1a47121303210 3 7 (-23039055209433) box27686_9_gram285 box27686_9_gram286
private theorem box27686_9_gram284_checked : box27686_9_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram276_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram284_run box27686_9_gram284_left_eq box27686_9_gram284_right_eq box27686_9_gram285_checked box27686_9_gram286_checked

def box27686_9_gram276 : Tree 12 := .split 17 0x5031914092302130321021735371a9419541843140313270213075a1a47143717031 1 10 (135438415910916) box27686_9_gram277 box27686_9_gram284
private theorem box27686_9_gram276_checked : box27686_9_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram252_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram276_run box27686_9_gram276_left_eq box27686_9_gram276_right_eq box27686_9_gram277_checked box27686_9_gram284_checked

def box27686_9_gram252 : Tree 12 := .split 2 0x437575a3 1 7 (-88640651402745) box27686_9_gram253 box27686_9_gram276
theorem box27686_9_gram252_checked : box27686_9_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram251_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram252_run box27686_9_gram252_left_eq box27686_9_gram252_right_eq box27686_9_gram253_checked box27686_9_gram276_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
