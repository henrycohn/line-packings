module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram93_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_25_gram151_run0 : Option (Grid 12) := box30328_25_gram151_run0Rows.map Grid.ofRows
private theorem box30328_25_gram151_run0_eq : (box30328_25_gram93_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_25_gram151_run0 := by decide +kernel

private theorem box30328_25_gram151_run : box30328_25_gram93_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_25_gram151_run0 :=
  box30328_25_gram151_run0_eq

private def box30328_25_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram151_run0 0 0 0 5 (72498875745468) false).map Grid.toRows)
private def box30328_25_gram151_left : Option (Grid 12) := box30328_25_gram151_leftRows.map Grid.ofRows
private theorem box30328_25_gram151_left_eq : splitChild? row30328Orientation.signs box30328_25_gram151_run0 0 0 0 5 (72498875745468) false = box30328_25_gram151_left := by decide +kernel

private def box30328_25_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram151_run0 0 0 0 5 (72498875745468) true).map Grid.toRows)
private def box30328_25_gram151_right : Option (Grid 12) := box30328_25_gram151_rightRows.map Grid.ofRows
private theorem box30328_25_gram151_right_eq : splitChild? row30328Orientation.signs box30328_25_gram151_run0 0 0 0 5 (72498875745468) true = box30328_25_gram151_right := by decide +kernel

private def box30328_25_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram151_left.bind (run row30328Orientation.signs 7 0x2150502121505021215050212150))).map Grid.toRows)
private def box30328_25_gram152_run0 : Option (Grid 12) := box30328_25_gram152_run0Rows.map Grid.ofRows
private theorem box30328_25_gram152_run0_eq : (box30328_25_gram151_left.bind (run row30328Orientation.signs 7 0x2150502121505021215050212150)) = box30328_25_gram152_run0 := by decide +kernel

private theorem box30328_25_gram152_run : box30328_25_gram151_left.bind (run row30328Orientation.signs 7 0x2150502121505021215050212150) = box30328_25_gram152_run0 :=
  box30328_25_gram152_run0_eq

def box30328_25_gram152 : Tree 12 := .close 7 0x2150502121505021215050212150
private theorem box30328_25_gram152_checked : box30328_25_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram151_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram152_run (by decide +kernel)

private theorem box30328_25_gram153_run : box30328_25_gram151_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram151_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram151_right

private def box30328_25_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram151_right 0 0 0 7 (163226658534249) false).map Grid.toRows)
private def box30328_25_gram153_left : Option (Grid 12) := box30328_25_gram153_leftRows.map Grid.ofRows
private theorem box30328_25_gram153_left_eq : splitChild? row30328Orientation.signs box30328_25_gram151_right 0 0 0 7 (163226658534249) false = box30328_25_gram153_left := by decide +kernel

private def box30328_25_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram151_right 0 0 0 7 (163226658534249) true).map Grid.toRows)
private def box30328_25_gram153_right : Option (Grid 12) := box30328_25_gram153_rightRows.map Grid.ofRows
private theorem box30328_25_gram153_right_eq : splitChild? row30328Orientation.signs box30328_25_gram151_right 0 0 0 7 (163226658534249) true = box30328_25_gram153_right := by decide +kernel

private theorem box30328_25_gram154_run : box30328_25_gram153_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram153_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram153_left

private def box30328_25_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram153_left 0 0 5 7 (-88720647377406) false).map Grid.toRows)
private def box30328_25_gram154_left : Option (Grid 12) := box30328_25_gram154_leftRows.map Grid.ofRows
private theorem box30328_25_gram154_left_eq : splitChild? row30328Orientation.signs box30328_25_gram153_left 0 0 5 7 (-88720647377406) false = box30328_25_gram154_left := by decide +kernel

private def box30328_25_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram153_left 0 0 5 7 (-88720647377406) true).map Grid.toRows)
private def box30328_25_gram154_right : Option (Grid 12) := box30328_25_gram154_rightRows.map Grid.ofRows
private theorem box30328_25_gram154_right_eq : splitChild? row30328Orientation.signs box30328_25_gram153_left 0 0 5 7 (-88720647377406) true = box30328_25_gram154_right := by decide +kernel

private def box30328_25_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram154_left.bind (run row30328Orientation.signs 6 0x807365b7b3a7b2a6ba758765))).map Grid.toRows)
private def box30328_25_gram155_run0 : Option (Grid 12) := box30328_25_gram155_run0Rows.map Grid.ofRows
private theorem box30328_25_gram155_run0_eq : (box30328_25_gram154_left.bind (run row30328Orientation.signs 6 0x807365b7b3a7b2a6ba758765)) = box30328_25_gram155_run0 := by decide +kernel

private theorem box30328_25_gram155_run : box30328_25_gram154_left.bind (run row30328Orientation.signs 6 0x807365b7b3a7b2a6ba758765) = box30328_25_gram155_run0 :=
  box30328_25_gram155_run0_eq

private def box30328_25_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram155_run0 0 0 0 5 (95180821442663) false).map Grid.toRows)
private def box30328_25_gram155_left : Option (Grid 12) := box30328_25_gram155_leftRows.map Grid.ofRows
private theorem box30328_25_gram155_left_eq : splitChild? row30328Orientation.signs box30328_25_gram155_run0 0 0 0 5 (95180821442663) false = box30328_25_gram155_left := by decide +kernel

private def box30328_25_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram155_run0 0 0 0 5 (95180821442663) true).map Grid.toRows)
private def box30328_25_gram155_right : Option (Grid 12) := box30328_25_gram155_rightRows.map Grid.ofRows
private theorem box30328_25_gram155_right_eq : splitChild? row30328Orientation.signs box30328_25_gram155_run0 0 0 0 5 (95180821442663) true = box30328_25_gram155_right := by decide +kernel

private def box30328_25_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram155_left.bind (run row30328Orientation.signs 22 0x763272517180713063203120321060b8b0a7a085807331808750865081503120a8b78073b052605287502150))).map Grid.toRows)
private def box30328_25_gram156_run0 : Option (Grid 12) := box30328_25_gram156_run0Rows.map Grid.ofRows
private theorem box30328_25_gram156_run0_eq : (box30328_25_gram155_left.bind (run row30328Orientation.signs 22 0x763272517180713063203120321060b8b0a7a085807331808750865081503120a8b78073b052605287502150)) = box30328_25_gram156_run0 := by decide +kernel

private theorem box30328_25_gram156_run : box30328_25_gram155_left.bind (run row30328Orientation.signs 22 0x763272517180713063203120321060b8b0a7a085807331808750865081503120a8b78073b052605287502150) = box30328_25_gram156_run0 :=
  box30328_25_gram156_run0_eq

def box30328_25_gram156 : Tree 12 := .close 22 0x763272517180713063203120321060b8b0a7a085807331808750865081503120a8b78073b052605287502150
private theorem box30328_25_gram156_checked : box30328_25_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram155_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram156_run (by decide +kernel)

private def box30328_25_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram155_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_25_gram157_run0 : Option (Grid 12) := box30328_25_gram157_run0Rows.map Grid.ofRows
private theorem box30328_25_gram157_run0_eq : (box30328_25_gram155_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_25_gram157_run0 := by decide +kernel

private theorem box30328_25_gram157_run : box30328_25_gram155_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_25_gram157_run0 :=
  box30328_25_gram157_run0_eq

private def box30328_25_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram157_run0 0 0 0 7 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram157_left : Option (Grid 12) := box30328_25_gram157_leftRows.map Grid.ofRows
private theorem box30328_25_gram157_left_eq : splitChild? row30328Orientation.signs box30328_25_gram157_run0 0 0 0 7 (140544712837054) false = box30328_25_gram157_left := by decide +kernel

private def box30328_25_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram157_run0 0 0 0 7 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram157_right : Option (Grid 12) := box30328_25_gram157_rightRows.map Grid.ofRows
private theorem box30328_25_gram157_right_eq : splitChild? row30328Orientation.signs box30328_25_gram157_run0 0 0 0 7 (140544712837054) true = box30328_25_gram157_right := by decide +kernel

private def box30328_25_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram157_left.bind (run row30328Orientation.signs 17 0x765161b065807180657087507650815065206120b0a760758073a072607287507120))).map Grid.toRows)
private def box30328_25_gram158_run0 : Option (Grid 12) := box30328_25_gram158_run0Rows.map Grid.ofRows
private theorem box30328_25_gram158_run0_eq : (box30328_25_gram157_left.bind (run row30328Orientation.signs 17 0x765161b065807180657087507650815065206120b0a760758073a072607287507120)) = box30328_25_gram158_run0 := by decide +kernel

private theorem box30328_25_gram158_run : box30328_25_gram157_left.bind (run row30328Orientation.signs 17 0x765161b065807180657087507650815065206120b0a760758073a072607287507120) = box30328_25_gram158_run0 :=
  box30328_25_gram158_run0_eq

def box30328_25_gram158 : Tree 12 := .close 17 0x765161b065807180657087507650815065206120b0a760758073a072607287507120
private theorem box30328_25_gram158_checked : box30328_25_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram157_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram158_run (by decide +kernel)

private def box30328_25_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram157_right.bind (run row30328Orientation.signs 14 0x70636372605263b86587b38787538650532053a7a372607232707230))).map Grid.toRows)
private def box30328_25_gram159_run0 : Option (Grid 12) := box30328_25_gram159_run0Rows.map Grid.ofRows
private theorem box30328_25_gram159_run0_eq : (box30328_25_gram157_right.bind (run row30328Orientation.signs 14 0x70636372605263b86587b38787538650532053a7a372607232707230)) = box30328_25_gram159_run0 := by decide +kernel

private theorem box30328_25_gram159_run : box30328_25_gram157_right.bind (run row30328Orientation.signs 14 0x70636372605263b86587b38787538650532053a7a372607232707230) = box30328_25_gram159_run0 :=
  box30328_25_gram159_run0_eq

def box30328_25_gram159 : Tree 12 := .close 14 0x70636372605263b86587b38787538650532053a7a372607232707230
private theorem box30328_25_gram159_checked : box30328_25_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram157_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram159_run (by decide +kernel)

def box30328_25_gram157 : Tree 12 := .split 2 0xb0522150 0 7 (140544712837054) box30328_25_gram158 box30328_25_gram159
private theorem box30328_25_gram157_checked : box30328_25_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram155_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram157_run box30328_25_gram157_left_eq box30328_25_gram157_right_eq box30328_25_gram158_checked box30328_25_gram159_checked

def box30328_25_gram155 : Tree 12 := .split 6 0x807365b7b3a7b2a6ba758765 0 5 (95180821442663) box30328_25_gram156 box30328_25_gram157
private theorem box30328_25_gram155_checked : box30328_25_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram154_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram155_run box30328_25_gram155_left_eq box30328_25_gram155_right_eq box30328_25_gram156_checked box30328_25_gram157_checked

private def box30328_25_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram154_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_25_gram160_run0 : Option (Grid 12) := box30328_25_gram160_run0Rows.map Grid.ofRows
private theorem box30328_25_gram160_run0_eq : (box30328_25_gram154_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_25_gram160_run0 := by decide +kernel

private theorem box30328_25_gram160_run : box30328_25_gram154_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_25_gram160_run0 :=
  box30328_25_gram160_run0_eq

def box30328_25_gram160 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_25_gram160_checked : box30328_25_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram154_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram160_run (by decide +kernel)

def box30328_25_gram154 : Tree 12 := .split 0 0x0 5 7 (-88720647377406) box30328_25_gram155 box30328_25_gram160
private theorem box30328_25_gram154_checked : box30328_25_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram153_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram154_run box30328_25_gram154_left_eq box30328_25_gram154_right_eq box30328_25_gram155_checked box30328_25_gram160_checked

private def box30328_25_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram153_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_25_gram161_run0 : Option (Grid 12) := box30328_25_gram161_run0Rows.map Grid.ofRows
private theorem box30328_25_gram161_run0_eq : (box30328_25_gram153_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_25_gram161_run0 := by decide +kernel

private theorem box30328_25_gram161_run : box30328_25_gram153_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_25_gram161_run0 :=
  box30328_25_gram161_run0_eq

def box30328_25_gram161 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_25_gram161_checked : box30328_25_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram153_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram161_run (by decide +kernel)

def box30328_25_gram153 : Tree 12 := .split 0 0x0 0 7 (163226658534249) box30328_25_gram154 box30328_25_gram161
private theorem box30328_25_gram153_checked : box30328_25_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram151_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram153_run box30328_25_gram153_left_eq box30328_25_gram153_right_eq box30328_25_gram154_checked box30328_25_gram161_checked

def box30328_25_gram151 : Tree 12 := .split 1 0x65a7 0 5 (72498875745468) box30328_25_gram152 box30328_25_gram153
theorem box30328_25_gram151_checked : box30328_25_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram93_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram151_run box30328_25_gram151_left_eq box30328_25_gram151_right_eq box30328_25_gram152_checked box30328_25_gram153_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
