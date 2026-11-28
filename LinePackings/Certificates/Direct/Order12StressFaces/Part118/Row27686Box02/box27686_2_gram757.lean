module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram701_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
private def box27686_2_gram757_run0 : Option (Grid 12) := box27686_2_gram757_run0Rows.map Grid.ofRows
private theorem box27686_2_gram757_run0_eq : (box27686_2_gram701_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_2_gram757_run0 := by decide +kernel

private theorem box27686_2_gram757_run : box27686_2_gram701_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_2_gram757_run0 :=
  box27686_2_gram757_run0_eq

private def box27686_2_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram757_run0 0 0 3 7 (83039566869948) false).map Grid.toRows)
private def box27686_2_gram757_left : Option (Grid 12) := box27686_2_gram757_leftRows.map Grid.ofRows
private theorem box27686_2_gram757_left_eq : splitChild? row27686Orientation.signs box27686_2_gram757_run0 0 0 3 7 (83039566869948) false = box27686_2_gram757_left := by decide +kernel

private def box27686_2_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram757_run0 0 0 3 7 (83039566869948) true).map Grid.toRows)
private def box27686_2_gram757_right : Option (Grid 12) := box27686_2_gram757_rightRows.map Grid.ofRows
private theorem box27686_2_gram757_right_eq : splitChild? row27686Orientation.signs box27686_2_gram757_run0 0 0 3 7 (83039566869948) true = box27686_2_gram757_right := by decide +kernel

private def box27686_2_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram757_left.bind (run row27686Orientation.signs 11 0x21a7a27332a02130a27332a0a273a0313270a0727031))).map Grid.toRows)
private def box27686_2_gram758_run0 : Option (Grid 12) := box27686_2_gram758_run0Rows.map Grid.ofRows
private theorem box27686_2_gram758_run0_eq : (box27686_2_gram757_left.bind (run row27686Orientation.signs 11 0x21a7a27332a02130a27332a0a273a0313270a0727031)) = box27686_2_gram758_run0 := by decide +kernel

private theorem box27686_2_gram758_run : box27686_2_gram757_left.bind (run row27686Orientation.signs 11 0x21a7a27332a02130a27332a0a273a0313270a0727031) = box27686_2_gram758_run0 :=
  box27686_2_gram758_run0_eq

private def box27686_2_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram758_run0 0 0 1 7 (-41173406838683) false).map Grid.toRows)
private def box27686_2_gram758_left : Option (Grid 12) := box27686_2_gram758_leftRows.map Grid.ofRows
private theorem box27686_2_gram758_left_eq : splitChild? row27686Orientation.signs box27686_2_gram758_run0 0 0 1 7 (-41173406838683) false = box27686_2_gram758_left := by decide +kernel

private def box27686_2_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram758_run0 0 0 1 7 (-41173406838683) true).map Grid.toRows)
private def box27686_2_gram758_right : Option (Grid 12) := box27686_2_gram758_rightRows.map Grid.ofRows
private theorem box27686_2_gram758_right_eq : splitChild? row27686Orientation.signs box27686_2_gram758_run0 0 0 1 7 (-41173406838683) true = box27686_2_gram758_right := by decide +kernel

private theorem box27686_2_gram759_run : box27686_2_gram758_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram758_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram758_left

private def box27686_2_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram758_left 0 0 1 10 (171442504839464) false).map Grid.toRows)
private def box27686_2_gram759_left : Option (Grid 12) := box27686_2_gram759_leftRows.map Grid.ofRows
private theorem box27686_2_gram759_left_eq : splitChild? row27686Orientation.signs box27686_2_gram758_left 0 0 1 10 (171442504839464) false = box27686_2_gram759_left := by decide +kernel

private def box27686_2_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram758_left 0 0 1 10 (171442504839464) true).map Grid.toRows)
private def box27686_2_gram759_right : Option (Grid 12) := box27686_2_gram759_rightRows.map Grid.ofRows
private theorem box27686_2_gram759_right_eq : splitChild? row27686Orientation.signs box27686_2_gram758_left 0 0 1 10 (171442504839464) true = box27686_2_gram759_right := by decide +kernel

private def box27686_2_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram759_left.bind (run row27686Orientation.signs 31 0x21a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273a0515031321021a7a273507353717051321021a7a27375a13210))).map Grid.toRows)
private def box27686_2_gram760_run0 : Option (Grid 12) := box27686_2_gram760_run0Rows.map Grid.ofRows
private theorem box27686_2_gram760_run0_eq : (box27686_2_gram759_left.bind (run row27686Orientation.signs 31 0x21a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273a0515031321021a7a273507353717051321021a7a27375a13210)) = box27686_2_gram760_run0 := by decide +kernel

private theorem box27686_2_gram760_run : box27686_2_gram759_left.bind (run row27686Orientation.signs 31 0x21a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273a0515031321021a7a273507353717051321021a7a27375a13210) = box27686_2_gram760_run0 :=
  box27686_2_gram760_run0_eq

private def box27686_2_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram760_run0 0 0 3 7 (70909319857051) false).map Grid.toRows)
private def box27686_2_gram760_left : Option (Grid 12) := box27686_2_gram760_leftRows.map Grid.ofRows
private theorem box27686_2_gram760_left_eq : splitChild? row27686Orientation.signs box27686_2_gram760_run0 0 0 3 7 (70909319857051) false = box27686_2_gram760_left := by decide +kernel

private def box27686_2_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram760_run0 0 0 3 7 (70909319857051) true).map Grid.toRows)
private def box27686_2_gram760_right : Option (Grid 12) := box27686_2_gram760_rightRows.map Grid.ofRows
private theorem box27686_2_gram760_right_eq : splitChild? row27686Orientation.signs box27686_2_gram760_run0 0 0 3 7 (70909319857051) true = box27686_2_gram760_right := by decide +kernel

private def box27686_2_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram760_left.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a32132a02130321032a721a7a2732173a072a3717031))).map Grid.toRows)
private def box27686_2_gram761_run0 : Option (Grid 12) := box27686_2_gram761_run0Rows.map Grid.ofRows
private theorem box27686_2_gram761_run0_eq : (box27686_2_gram760_left.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a32132a02130321032a721a7a2732173a072a3717031)) = box27686_2_gram761_run0 := by decide +kernel

private theorem box27686_2_gram761_run : box27686_2_gram760_left.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a32132a02130321032a721a7a2732173a072a3717031) = box27686_2_gram761_run0 :=
  box27686_2_gram761_run0_eq

def box27686_2_gram761 : Tree 12 := .close 16 0x312032a721a7a273a372a32132a02130321032a721a7a2732173a072a3717031
private theorem box27686_2_gram761_checked : box27686_2_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram760_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram761_run (by decide +kernel)

private def box27686_2_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram760_right.bind (run row27686Orientation.signs 7 0x312032a721a7a273a372a3713210))).map Grid.toRows)
private def box27686_2_gram762_run0 : Option (Grid 12) := box27686_2_gram762_run0Rows.map Grid.ofRows
private theorem box27686_2_gram762_run0_eq : (box27686_2_gram760_right.bind (run row27686Orientation.signs 7 0x312032a721a7a273a372a3713210)) = box27686_2_gram762_run0 := by decide +kernel

private theorem box27686_2_gram762_run : box27686_2_gram760_right.bind (run row27686Orientation.signs 7 0x312032a721a7a273a372a3713210) = box27686_2_gram762_run0 :=
  box27686_2_gram762_run0_eq

def box27686_2_gram762 : Tree 12 := .close 7 0x312032a721a7a273a372a3713210
private theorem box27686_2_gram762_checked : box27686_2_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram760_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram762_run (by decide +kernel)

def box27686_2_gram760 : Tree 12 := .split 31 0x21a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273a0515031321021a7a273507353717051321021a7a27375a13210 3 7 (70909319857051) box27686_2_gram761 box27686_2_gram762
private theorem box27686_2_gram760_checked : box27686_2_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram759_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram760_run box27686_2_gram760_left_eq box27686_2_gram760_right_eq box27686_2_gram761_checked box27686_2_gram762_checked

private def box27686_2_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram759_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_2_gram763_run0 : Option (Grid 12) := box27686_2_gram763_run0Rows.map Grid.ofRows
private theorem box27686_2_gram763_run0_eq : (box27686_2_gram759_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_2_gram763_run0 := by decide +kernel

private theorem box27686_2_gram763_run : box27686_2_gram759_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_2_gram763_run0 :=
  box27686_2_gram763_run0_eq

def box27686_2_gram763 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_2_gram763_checked : box27686_2_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram759_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram763_run (by decide +kernel)

def box27686_2_gram759 : Tree 12 := .split 0 0x0 1 10 (171442504839464) box27686_2_gram760 box27686_2_gram763
private theorem box27686_2_gram759_checked : box27686_2_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram758_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram759_run box27686_2_gram759_left_eq box27686_2_gram759_right_eq box27686_2_gram760_checked box27686_2_gram763_checked

private def box27686_2_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram758_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210))).map Grid.toRows)
private def box27686_2_gram764_run0 : Option (Grid 12) := box27686_2_gram764_run0Rows.map Grid.ofRows
private theorem box27686_2_gram764_run0_eq : (box27686_2_gram758_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210)) = box27686_2_gram764_run0 := by decide +kernel

private theorem box27686_2_gram764_run : box27686_2_gram758_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210) = box27686_2_gram764_run0 :=
  box27686_2_gram764_run0_eq

def box27686_2_gram764 : Tree 12 := .close 6 0x312032a721a7a273a3713210
private theorem box27686_2_gram764_checked : box27686_2_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram758_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram764_run (by decide +kernel)

def box27686_2_gram758 : Tree 12 := .split 11 0x21a7a27332a02130a27332a0a273a0313270a0727031 1 7 (-41173406838683) box27686_2_gram759 box27686_2_gram764
private theorem box27686_2_gram758_checked : box27686_2_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram757_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram758_run box27686_2_gram758_left_eq box27686_2_gram758_right_eq box27686_2_gram759_checked box27686_2_gram764_checked

private def box27686_2_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram757_right.bind (run row27686Orientation.signs 16 0x321032a721a7a273a372a3212130321021a7a273327121303210213032a7a273))).map Grid.toRows)
private def box27686_2_gram765_run0 : Option (Grid 12) := box27686_2_gram765_run0Rows.map Grid.ofRows
private theorem box27686_2_gram765_run0_eq : (box27686_2_gram757_right.bind (run row27686Orientation.signs 16 0x321032a721a7a273a372a3212130321021a7a273327121303210213032a7a273)) = box27686_2_gram765_run0 := by decide +kernel

private theorem box27686_2_gram765_run : box27686_2_gram757_right.bind (run row27686Orientation.signs 16 0x321032a721a7a273a372a3212130321021a7a273327121303210213032a7a273) = box27686_2_gram765_run0 :=
  box27686_2_gram765_run0_eq

def box27686_2_gram765 : Tree 12 := .close 16 0x321032a721a7a273a372a3212130321021a7a273327121303210213032a7a273
private theorem box27686_2_gram765_checked : box27686_2_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram757_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram765_run (by decide +kernel)

def box27686_2_gram757 : Tree 12 := .split 1 0xa351 3 7 (83039566869948) box27686_2_gram758 box27686_2_gram765
theorem box27686_2_gram757_checked : box27686_2_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram701_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram757_run box27686_2_gram757_left_eq box27686_2_gram757_right_eq box27686_2_gram758_checked box27686_2_gram765_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
