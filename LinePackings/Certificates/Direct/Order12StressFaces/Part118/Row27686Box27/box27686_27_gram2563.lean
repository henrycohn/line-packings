module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2523_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_27_gram2563_run0 : Option (Grid 12) := box27686_27_gram2563_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2563_run0_eq : (box27686_27_gram2523_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_27_gram2563_run0 := by decide +kernel

private theorem box27686_27_gram2563_run : box27686_27_gram2523_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_27_gram2563_run0 :=
  box27686_27_gram2563_run0_eq

private def box27686_27_gram2563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2563_run0 0 0 3 7 (79414942789378) false).map Grid.toRows)
private def box27686_27_gram2563_left : Option (Grid 12) := box27686_27_gram2563_leftRows.map Grid.ofRows
private theorem box27686_27_gram2563_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2563_run0 0 0 3 7 (79414942789378) false = box27686_27_gram2563_left := by decide +kernel

private def box27686_27_gram2563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2563_run0 0 0 3 7 (79414942789378) true).map Grid.toRows)
private def box27686_27_gram2563_right : Option (Grid 12) := box27686_27_gram2563_rightRows.map Grid.ofRows
private theorem box27686_27_gram2563_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2563_run0 0 0 3 7 (79414942789378) true = box27686_27_gram2563_right := by decide +kernel

private def box27686_27_gram2564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2563_left.bind (run row27686Orientation.signs 8 0x217332a0a273a031a072a37170313270))).map Grid.toRows)
private def box27686_27_gram2564_run0 : Option (Grid 12) := box27686_27_gram2564_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2564_run0_eq : (box27686_27_gram2563_left.bind (run row27686Orientation.signs 8 0x217332a0a273a031a072a37170313270)) = box27686_27_gram2564_run0 := by decide +kernel

private theorem box27686_27_gram2564_run : box27686_27_gram2563_left.bind (run row27686Orientation.signs 8 0x217332a0a273a031a072a37170313270) = box27686_27_gram2564_run0 :=
  box27686_27_gram2564_run0_eq

private def box27686_27_gram2564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2564_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram2564_left : Option (Grid 12) := box27686_27_gram2564_leftRows.map Grid.ofRows
private theorem box27686_27_gram2564_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2564_run0 0 0 1 10 (152481891742644) false = box27686_27_gram2564_left := by decide +kernel

private def box27686_27_gram2564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2564_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram2564_right : Option (Grid 12) := box27686_27_gram2564_rightRows.map Grid.ofRows
private theorem box27686_27_gram2564_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2564_run0 0 0 1 10 (152481891742644) true = box27686_27_gram2564_right := by decide +kernel

private def box27686_27_gram2565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2564_left.bind (run row27686Orientation.signs 6 0x32a0a273637243a775a1a471))).map Grid.toRows)
private def box27686_27_gram2565_run0 : Option (Grid 12) := box27686_27_gram2565_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2565_run0_eq : (box27686_27_gram2564_left.bind (run row27686Orientation.signs 6 0x32a0a273637243a775a1a471)) = box27686_27_gram2565_run0 := by decide +kernel

private theorem box27686_27_gram2565_run : box27686_27_gram2564_left.bind (run row27686Orientation.signs 6 0x32a0a273637243a775a1a471) = box27686_27_gram2565_run0 :=
  box27686_27_gram2565_run0_eq

private def box27686_27_gram2565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2565_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2565_left : Option (Grid 12) := box27686_27_gram2565_leftRows.map Grid.ofRows
private theorem box27686_27_gram2565_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2565_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2565_left := by decide +kernel

private def box27686_27_gram2565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2565_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2565_right : Option (Grid 12) := box27686_27_gram2565_rightRows.map Grid.ofRows
private theorem box27686_27_gram2565_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2565_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2565_right := by decide +kernel

private def box27686_27_gram2566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2565_left.bind (run row27686Orientation.signs 28 0x32a06175a051705150317621213021a761a5a273a6537653635280a15371403132a032a7a2735273a0735073a07275a1a371537143717031))).map Grid.toRows)
private def box27686_27_gram2566_run0 : Option (Grid 12) := box27686_27_gram2566_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2566_run0_eq : (box27686_27_gram2565_left.bind (run row27686Orientation.signs 28 0x32a06175a051705150317621213021a761a5a273a6537653635280a15371403132a032a7a2735273a0735073a07275a1a371537143717031)) = box27686_27_gram2566_run0 := by decide +kernel

private theorem box27686_27_gram2566_run : box27686_27_gram2565_left.bind (run row27686Orientation.signs 28 0x32a06175a051705150317621213021a761a5a273a6537653635280a15371403132a032a7a2735273a0735073a07275a1a371537143717031) = box27686_27_gram2566_run0 :=
  box27686_27_gram2566_run0_eq

private def box27686_27_gram2566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2566_run0 0 0 3 7 (73526531741824) false).map Grid.toRows)
private def box27686_27_gram2566_left : Option (Grid 12) := box27686_27_gram2566_leftRows.map Grid.ofRows
private theorem box27686_27_gram2566_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2566_run0 0 0 3 7 (73526531741824) false = box27686_27_gram2566_left := by decide +kernel

private def box27686_27_gram2566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2566_run0 0 0 3 7 (73526531741824) true).map Grid.toRows)
private def box27686_27_gram2566_right : Option (Grid 12) := box27686_27_gram2566_rightRows.map Grid.ofRows
private theorem box27686_27_gram2566_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2566_run0 0 0 3 7 (73526531741824) true = box27686_27_gram2566_right := by decide +kernel

private def box27686_27_gram2567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2566_left.bind (run row27686Orientation.signs 32 0x96b898b696a3a372a6218621a3216321a94098402130321084a781a721a7617587a382a380a3a2738273a073a37282a1762132a0213032a721a787a3a273a372a072a3717031))).map Grid.toRows)
private def box27686_27_gram2567_run0 : Option (Grid 12) := box27686_27_gram2567_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2567_run0_eq : (box27686_27_gram2566_left.bind (run row27686Orientation.signs 32 0x96b898b696a3a372a6218621a3216321a94098402130321084a781a721a7617587a382a380a3a2738273a073a37282a1762132a0213032a721a787a3a273a372a072a3717031)) = box27686_27_gram2567_run0 := by decide +kernel

private def box27686_27_gram2567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2567_run0.bind (run row27686Orientation.signs 3 0x96b898b696a3))).map Grid.toRows)
private def box27686_27_gram2567_run32 : Option (Grid 12) := box27686_27_gram2567_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2567_run32_eq : (box27686_27_gram2567_run0.bind (run row27686Orientation.signs 3 0x96b898b696a3)) = box27686_27_gram2567_run32 := by decide +kernel

private theorem box27686_27_gram2567_run : box27686_27_gram2566_left.bind (run row27686Orientation.signs 35 0x96b898b696a3a372a6218621a3216321a94098402130321084a781a721a7617587a382a380a3a2738273a073a37282a1762132a0213032a721a787a3a273a372a072a3717031) = box27686_27_gram2567_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x96b898b696a3a372a6218621a3216321a94098402130321084a781a721a7617587a382a380a3a2738273a073a37282a1762132a0213032a721a787a3a273a372a072a3717031 box27686_27_gram2567_run0_eq (box27686_27_gram2567_run32_eq)

def box27686_27_gram2567 : Tree 12 := .close 35 0x96b898b696a3a372a6218621a3216321a94098402130321084a781a721a7617587a382a380a3a2738273a073a37282a1762132a0213032a721a787a3a273a372a072a3717031
private theorem box27686_27_gram2567_checked : box27686_27_gram2567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2566_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2567_run (by decide +kernel)

private def box27686_27_gram2568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2566_right.bind (run row27686Orientation.signs 32 0x63a996b898b686a5637596a385a3a6738573a372a6217621a321632198a032a0a9402130321032a721a7617587a380a3a2732173a073a372a072a3715371703176212130))).map Grid.toRows)
private def box27686_27_gram2568_run0 : Option (Grid 12) := box27686_27_gram2568_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2568_run0_eq : (box27686_27_gram2566_right.bind (run row27686Orientation.signs 32 0x63a996b898b686a5637596a385a3a6738573a372a6217621a321632198a032a0a9402130321032a721a7617587a380a3a2732173a073a372a072a3715371703176212130)) = box27686_27_gram2568_run0 := by decide +kernel

private def box27686_27_gram2568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2568_run0.bind (run row27686Orientation.signs 2 0x63a996b8))).map Grid.toRows)
private def box27686_27_gram2568_run32 : Option (Grid 12) := box27686_27_gram2568_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2568_run32_eq : (box27686_27_gram2568_run0.bind (run row27686Orientation.signs 2 0x63a996b8)) = box27686_27_gram2568_run32 := by decide +kernel

private theorem box27686_27_gram2568_run : box27686_27_gram2566_right.bind (run row27686Orientation.signs 34 0x63a996b898b686a5637596a385a3a6738573a372a6217621a321632198a032a0a9402130321032a721a7617587a380a3a2732173a073a372a072a3715371703176212130) = box27686_27_gram2568_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63a996b898b686a5637596a385a3a6738573a372a6217621a321632198a032a0a9402130321032a721a7617587a380a3a2732173a073a372a072a3715371703176212130 box27686_27_gram2568_run0_eq (box27686_27_gram2568_run32_eq)

def box27686_27_gram2568 : Tree 12 := .close 34 0x63a996b898b686a5637596a385a3a6738573a372a6217621a321632198a032a0a9402130321032a721a7617587a380a3a2732173a073a372a072a3715371703176212130
private theorem box27686_27_gram2568_checked : box27686_27_gram2568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2566_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2568_run (by decide +kernel)

def box27686_27_gram2566 : Tree 12 := .split 28 0x32a06175a051705150317621213021a761a5a273a6537653635280a15371403132a032a7a2735273a0735073a07275a1a371537143717031 3 7 (73526531741824) box27686_27_gram2567 box27686_27_gram2568
private theorem box27686_27_gram2566_checked : box27686_27_gram2566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2565_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2566_run box27686_27_gram2566_left_eq box27686_27_gram2566_right_eq box27686_27_gram2567_checked box27686_27_gram2568_checked

private def box27686_27_gram2569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2565_right.bind (run row27686Orientation.signs 13 0x321021a7a273a37232a02130321032a721a7a273a072a3717031))).map Grid.toRows)
private def box27686_27_gram2569_run0 : Option (Grid 12) := box27686_27_gram2569_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2569_run0_eq : (box27686_27_gram2565_right.bind (run row27686Orientation.signs 13 0x321021a7a273a37232a02130321032a721a7a273a072a3717031)) = box27686_27_gram2569_run0 := by decide +kernel

private theorem box27686_27_gram2569_run : box27686_27_gram2565_right.bind (run row27686Orientation.signs 13 0x321021a7a273a37232a02130321032a721a7a273a072a3717031) = box27686_27_gram2569_run0 :=
  box27686_27_gram2569_run0_eq

def box27686_27_gram2569 : Tree 12 := .close 13 0x321021a7a273a37232a02130321032a721a7a273a072a3717031
private theorem box27686_27_gram2569_checked : box27686_27_gram2569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2565_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2569_run (by decide +kernel)

def box27686_27_gram2565 : Tree 12 := .split 6 0x32a0a273637243a775a1a471 1 7 (-39416545444152) box27686_27_gram2566 box27686_27_gram2569
private theorem box27686_27_gram2565_checked : box27686_27_gram2565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2564_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2565_run box27686_27_gram2565_left_eq box27686_27_gram2565_right_eq box27686_27_gram2566_checked box27686_27_gram2569_checked

private def box27686_27_gram2570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2564_right.bind (run row27686Orientation.signs 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031))).map Grid.toRows)
private def box27686_27_gram2570_run0 : Option (Grid 12) := box27686_27_gram2570_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2570_run0_eq : (box27686_27_gram2564_right.bind (run row27686Orientation.signs 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031)) = box27686_27_gram2570_run0 := by decide +kernel

private theorem box27686_27_gram2570_run : box27686_27_gram2564_right.bind (run row27686Orientation.signs 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031) = box27686_27_gram2570_run0 :=
  box27686_27_gram2570_run0_eq

def box27686_27_gram2570 : Tree 12 := .close 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031
private theorem box27686_27_gram2570_checked : box27686_27_gram2570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2564_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2570_run (by decide +kernel)

def box27686_27_gram2564 : Tree 12 := .split 8 0x217332a0a273a031a072a37170313270 1 10 (152481891742644) box27686_27_gram2565 box27686_27_gram2570
private theorem box27686_27_gram2564_checked : box27686_27_gram2564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2563_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2564_run box27686_27_gram2564_left_eq box27686_27_gram2564_right_eq box27686_27_gram2565_checked box27686_27_gram2570_checked

private def box27686_27_gram2571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2563_right.bind (run row27686Orientation.signs 32 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a2732130321021a7a2733270213032a7a37170313270))).map Grid.toRows)
private def box27686_27_gram2571_run0 : Option (Grid 12) := box27686_27_gram2571_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2571_run0_eq : (box27686_27_gram2563_right.bind (run row27686Orientation.signs 32 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a2732130321021a7a2733270213032a7a37170313270)) = box27686_27_gram2571_run0 := by decide +kernel

private def box27686_27_gram2571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2571_run0.bind (run row27686Orientation.signs 4 0x321032a721a7a273))).map Grid.toRows)
private def box27686_27_gram2571_run32 : Option (Grid 12) := box27686_27_gram2571_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2571_run32_eq : (box27686_27_gram2571_run0.bind (run row27686Orientation.signs 4 0x321032a721a7a273)) = box27686_27_gram2571_run32 := by decide +kernel

private theorem box27686_27_gram2571_run : box27686_27_gram2563_right.bind (run row27686Orientation.signs 36 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a2732130321021a7a2733270213032a7a37170313270) = box27686_27_gram2571_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a2732130321021a7a2733270213032a7a37170313270 box27686_27_gram2571_run0_eq (box27686_27_gram2571_run32_eq)

def box27686_27_gram2571 : Tree 12 := .close 36 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a2732130321021a7a2733270213032a7a37170313270
private theorem box27686_27_gram2571_checked : box27686_27_gram2571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2563_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2571_run (by decide +kernel)

def box27686_27_gram2563 : Tree 12 := .split 1 0x7031 3 7 (79414942789378) box27686_27_gram2564 box27686_27_gram2571
theorem box27686_27_gram2563_checked : box27686_27_gram2563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2523_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2563_run box27686_27_gram2563_left_eq box27686_27_gram2563_right_eq box27686_27_gram2564_checked box27686_27_gram2571_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
