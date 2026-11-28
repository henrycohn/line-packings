module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram2723_run : box27686_28_gram2677_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2677_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2677_right

private def box27686_28_gram2723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2677_right 0 0 3 7 (79764736570182) false).map Grid.toRows)
private def box27686_28_gram2723_left : Option (Grid 12) := box27686_28_gram2723_leftRows.map Grid.ofRows
private theorem box27686_28_gram2723_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2677_right 0 0 3 7 (79764736570182) false = box27686_28_gram2723_left := by decide +kernel

private def box27686_28_gram2723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2677_right 0 0 3 7 (79764736570182) true).map Grid.toRows)
private def box27686_28_gram2723_right : Option (Grid 12) := box27686_28_gram2723_rightRows.map Grid.ofRows
private theorem box27686_28_gram2723_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2677_right 0 0 3 7 (79764736570182) true = box27686_28_gram2723_right := by decide +kernel

private def box27686_28_gram2724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2723_left.bind (run row27686Orientation.signs 8 0x217332a0a273a0313270a072a3717031))).map Grid.toRows)
private def box27686_28_gram2724_run0 : Option (Grid 12) := box27686_28_gram2724_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2724_run0_eq : (box27686_28_gram2723_left.bind (run row27686Orientation.signs 8 0x217332a0a273a0313270a072a3717031)) = box27686_28_gram2724_run0 := by decide +kernel

private theorem box27686_28_gram2724_run : box27686_28_gram2723_left.bind (run row27686Orientation.signs 8 0x217332a0a273a0313270a072a3717031) = box27686_28_gram2724_run0 :=
  box27686_28_gram2724_run0_eq

private def box27686_28_gram2724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2724_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram2724_left : Option (Grid 12) := box27686_28_gram2724_leftRows.map Grid.ofRows
private theorem box27686_28_gram2724_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2724_run0 0 0 1 10 (152780222060810) false = box27686_28_gram2724_left := by decide +kernel

private def box27686_28_gram2724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2724_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram2724_right : Option (Grid 12) := box27686_28_gram2724_rightRows.map Grid.ofRows
private theorem box27686_28_gram2724_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2724_run0 0 0 1 10 (152780222060810) true = box27686_28_gram2724_right := by decide +kernel

private def box27686_28_gram2725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2724_left.bind (run row27686Orientation.signs 4 0x637243a775a1a471))).map Grid.toRows)
private def box27686_28_gram2725_run0 : Option (Grid 12) := box27686_28_gram2725_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2725_run0_eq : (box27686_28_gram2724_left.bind (run row27686Orientation.signs 4 0x637243a775a1a471)) = box27686_28_gram2725_run0 := by decide +kernel

private theorem box27686_28_gram2725_run : box27686_28_gram2724_left.bind (run row27686Orientation.signs 4 0x637243a775a1a471) = box27686_28_gram2725_run0 :=
  box27686_28_gram2725_run0_eq

private def box27686_28_gram2725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2725_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram2725_left : Option (Grid 12) := box27686_28_gram2725_leftRows.map Grid.ofRows
private theorem box27686_28_gram2725_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2725_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram2725_left := by decide +kernel

private def box27686_28_gram2725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2725_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram2725_right : Option (Grid 12) := box27686_28_gram2725_rightRows.map Grid.ofRows
private theorem box27686_28_gram2725_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2725_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram2725_right := by decide +kernel

private def box27686_28_gram2726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2725_left.bind (run row27686Orientation.signs 27 0x6175a273a372762132a02130a0517051503161a5a2735073a653765363525371403132a032a7a2735273a073a07275a1a37153717031))).map Grid.toRows)
private def box27686_28_gram2726_run0 : Option (Grid 12) := box27686_28_gram2726_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2726_run0_eq : (box27686_28_gram2725_left.bind (run row27686Orientation.signs 27 0x6175a273a372762132a02130a0517051503161a5a2735073a653765363525371403132a032a7a2735273a073a07275a1a37153717031)) = box27686_28_gram2726_run0 := by decide +kernel

private theorem box27686_28_gram2726_run : box27686_28_gram2725_left.bind (run row27686Orientation.signs 27 0x6175a273a372762132a02130a0517051503161a5a2735073a653765363525371403132a032a7a2735273a073a07275a1a37153717031) = box27686_28_gram2726_run0 :=
  box27686_28_gram2726_run0_eq

private def box27686_28_gram2726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2726_run0 0 0 3 7 (73883828969325) false).map Grid.toRows)
private def box27686_28_gram2726_left : Option (Grid 12) := box27686_28_gram2726_leftRows.map Grid.ofRows
private theorem box27686_28_gram2726_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2726_run0 0 0 3 7 (73883828969325) false = box27686_28_gram2726_left := by decide +kernel

private def box27686_28_gram2726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2726_run0 0 0 3 7 (73883828969325) true).map Grid.toRows)
private def box27686_28_gram2726_right : Option (Grid 12) := box27686_28_gram2726_rightRows.map Grid.ofRows
private theorem box27686_28_gram2726_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2726_run0 0 0 3 7 (73883828969325) true = box27686_28_gram2726_right := by decide +kernel

private def box27686_28_gram2727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2726_left.bind (run row27686Orientation.signs 32 0x96b898b696a3a372a6218621a3216321a94098402130321084a781a721a761a587a382a380a3a2738273a073a37282a180a14031a62132a02130321032a721a7617587a3a273a073a372a072a37143717031762132a02130))).map Grid.toRows)
private def box27686_28_gram2727_run0 : Option (Grid 12) := box27686_28_gram2727_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2727_run0_eq : (box27686_28_gram2726_left.bind (run row27686Orientation.signs 32 0x96b898b696a3a372a6218621a3216321a94098402130321084a781a721a761a587a382a380a3a2738273a073a37282a180a14031a62132a02130321032a721a7617587a3a273a073a372a072a37143717031762132a02130)) = box27686_28_gram2727_run0 := by decide +kernel

private def box27686_28_gram2727_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2727_run0.bind (run row27686Orientation.signs 12 0x96b898b696a3a372a6218621a3216321a940984021303210))).map Grid.toRows)
private def box27686_28_gram2727_run32 : Option (Grid 12) := box27686_28_gram2727_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2727_run32_eq : (box27686_28_gram2727_run0.bind (run row27686Orientation.signs 12 0x96b898b696a3a372a6218621a3216321a940984021303210)) = box27686_28_gram2727_run32 := by decide +kernel

private theorem box27686_28_gram2727_run : box27686_28_gram2726_left.bind (run row27686Orientation.signs 44 0x96b898b696a3a372a6218621a3216321a94098402130321084a781a721a761a587a382a380a3a2738273a073a37282a180a14031a62132a02130321032a721a7617587a3a273a073a372a072a37143717031762132a02130) = box27686_28_gram2727_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x96b898b696a3a372a6218621a3216321a94098402130321084a781a721a761a587a382a380a3a2738273a073a37282a180a14031a62132a02130321032a721a7617587a3a273a073a372a072a37143717031762132a02130 box27686_28_gram2727_run0_eq (box27686_28_gram2727_run32_eq)

def box27686_28_gram2727 : Tree 12 := .close 44 0x96b898b696a3a372a6218621a3216321a94098402130321084a781a721a761a587a382a380a3a2738273a073a37282a180a14031a62132a02130321032a721a7617587a3a273a073a372a072a37143717031762132a02130
private theorem box27686_28_gram2727_checked : box27686_28_gram2727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2726_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2727_run (by decide +kernel)

private def box27686_28_gram2728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2726_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a686a5637596a385a3a6738573a372a6217621a321632198a032a0a9402130321032a721a7617587a380a3a2732173a073a372a072a3717031762132a0))).map Grid.toRows)
private def box27686_28_gram2728_run0 : Option (Grid 12) := box27686_28_gram2728_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2728_run0_eq : (box27686_28_gram2726_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a686a5637596a385a3a6738573a372a6217621a321632198a032a0a9402130321032a721a7617587a380a3a2732173a073a372a072a3717031762132a0)) = box27686_28_gram2728_run0 := by decide +kernel

private def box27686_28_gram2728_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2728_run0.bind (run row27686Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27686_28_gram2728_run32 : Option (Grid 12) := box27686_28_gram2728_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2728_run32_eq : (box27686_28_gram2728_run0.bind (run row27686Orientation.signs 2 0x63b996b8)) = box27686_28_gram2728_run32 := by decide +kernel

private theorem box27686_28_gram2728_run : box27686_28_gram2726_right.bind (run row27686Orientation.signs 34 0x63b996b898b6b3a686a5637596a385a3a6738573a372a6217621a321632198a032a0a9402130321032a721a7617587a380a3a2732173a073a372a072a3717031762132a0) = box27686_28_gram2728_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63b996b898b6b3a686a5637596a385a3a6738573a372a6217621a321632198a032a0a9402130321032a721a7617587a380a3a2732173a073a372a072a3717031762132a0 box27686_28_gram2728_run0_eq (box27686_28_gram2728_run32_eq)

def box27686_28_gram2728 : Tree 12 := .close 34 0x63b996b898b6b3a686a5637596a385a3a6738573a372a6217621a321632198a032a0a9402130321032a721a7617587a380a3a2732173a073a372a072a3717031762132a0
private theorem box27686_28_gram2728_checked : box27686_28_gram2728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2726_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2728_run (by decide +kernel)

def box27686_28_gram2726 : Tree 12 := .split 27 0x6175a273a372762132a02130a0517051503161a5a2735073a653765363525371403132a032a7a2735273a073a07275a1a37153717031 3 7 (73883828969325) box27686_28_gram2727 box27686_28_gram2728
private theorem box27686_28_gram2726_checked : box27686_28_gram2726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2725_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2726_run box27686_28_gram2726_left_eq box27686_28_gram2726_right_eq box27686_28_gram2727_checked box27686_28_gram2728_checked

private def box27686_28_gram2729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2725_right.bind (run row27686Orientation.signs 13 0x321021a7a273a37232a02130321032a721a7a273a072a3717031))).map Grid.toRows)
private def box27686_28_gram2729_run0 : Option (Grid 12) := box27686_28_gram2729_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2729_run0_eq : (box27686_28_gram2725_right.bind (run row27686Orientation.signs 13 0x321021a7a273a37232a02130321032a721a7a273a072a3717031)) = box27686_28_gram2729_run0 := by decide +kernel

private theorem box27686_28_gram2729_run : box27686_28_gram2725_right.bind (run row27686Orientation.signs 13 0x321021a7a273a37232a02130321032a721a7a273a072a3717031) = box27686_28_gram2729_run0 :=
  box27686_28_gram2729_run0_eq

def box27686_28_gram2729 : Tree 12 := .close 13 0x321021a7a273a37232a02130321032a721a7a273a072a3717031
private theorem box27686_28_gram2729_checked : box27686_28_gram2729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2725_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2729_run (by decide +kernel)

def box27686_28_gram2725 : Tree 12 := .split 4 0x637243a775a1a471 1 7 (-39887057426491) box27686_28_gram2726 box27686_28_gram2729
private theorem box27686_28_gram2725_checked : box27686_28_gram2725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2724_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2725_run box27686_28_gram2725_left_eq box27686_28_gram2725_right_eq box27686_28_gram2726_checked box27686_28_gram2729_checked

private def box27686_28_gram2730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2724_right.bind (run row27686Orientation.signs 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031))).map Grid.toRows)
private def box27686_28_gram2730_run0 : Option (Grid 12) := box27686_28_gram2730_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2730_run0_eq : (box27686_28_gram2724_right.bind (run row27686Orientation.signs 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031)) = box27686_28_gram2730_run0 := by decide +kernel

private theorem box27686_28_gram2730_run : box27686_28_gram2724_right.bind (run row27686Orientation.signs 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031) = box27686_28_gram2730_run0 :=
  box27686_28_gram2730_run0_eq

def box27686_28_gram2730 : Tree 12 := .close 13 0x321032a721a7a273a32132a02130321032a721a7a273a371a031
private theorem box27686_28_gram2730_checked : box27686_28_gram2730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2724_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2730_run (by decide +kernel)

def box27686_28_gram2724 : Tree 12 := .split 8 0x217332a0a273a0313270a072a3717031 1 10 (152780222060810) box27686_28_gram2725 box27686_28_gram2730
private theorem box27686_28_gram2724_checked : box27686_28_gram2724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2723_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2724_run box27686_28_gram2724_left_eq box27686_28_gram2724_right_eq box27686_28_gram2725_checked box27686_28_gram2730_checked

private def box27686_28_gram2731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2723_right.bind (run row27686Orientation.signs 32 0x312032a721a7a273a372a3212130321021a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031))).map Grid.toRows)
private def box27686_28_gram2731_run0 : Option (Grid 12) := box27686_28_gram2731_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2731_run0_eq : (box27686_28_gram2723_right.bind (run row27686Orientation.signs 32 0x312032a721a7a273a372a3212130321021a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031)) = box27686_28_gram2731_run0 := by decide +kernel

private def box27686_28_gram2731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2731_run0.bind (run row27686Orientation.signs 2 0x312032a7))).map Grid.toRows)
private def box27686_28_gram2731_run32 : Option (Grid 12) := box27686_28_gram2731_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2731_run32_eq : (box27686_28_gram2731_run0.bind (run row27686Orientation.signs 2 0x312032a7)) = box27686_28_gram2731_run32 := by decide +kernel

private theorem box27686_28_gram2731_run : box27686_28_gram2723_right.bind (run row27686Orientation.signs 34 0x312032a721a7a273a372a3212130321021a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031) = box27686_28_gram2731_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x312032a721a7a273a372a3212130321021a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031 box27686_28_gram2731_run0_eq (box27686_28_gram2731_run32_eq)

def box27686_28_gram2731 : Tree 12 := .close 34 0x312032a721a7a273a372a3212130321021a7a273a372a3212130321021a7a273a3722130321021a7a2732130321021a7a27332a02130a273327032a7a073a072a3717031
private theorem box27686_28_gram2731_checked : box27686_28_gram2731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2723_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2731_run (by decide +kernel)

def box27686_28_gram2723 : Tree 12 := .split 0 0x0 3 7 (79764736570182) box27686_28_gram2724 box27686_28_gram2731
theorem box27686_28_gram2723_checked : box27686_28_gram2723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2677_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2723_run box27686_28_gram2723_left_eq box27686_28_gram2723_right_eq box27686_28_gram2724_checked box27686_28_gram2731_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
