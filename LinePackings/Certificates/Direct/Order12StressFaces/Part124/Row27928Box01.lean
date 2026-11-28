module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27928 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27928_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27928Pattern row27928Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27928_1_start : Option (Grid 12) := box27928_1_startRows.map Grid.ofRows
private theorem box27928_1_start_eq : (some (angleStart row27928Pattern row27928Cuts (204157319045446, 204526754952379))) = box27928_1_start := by decide +kernel

private def box27928_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_start.bind (run row27928Orientation.signs 3 0x2130b398b653))).map Grid.toRows)
private def box27928_1_gram0_run0 : Option (Grid 12) := box27928_1_gram0_run0Rows.map Grid.ofRows
private theorem box27928_1_gram0_run0_eq : (box27928_1_start.bind (run row27928Orientation.signs 3 0x2130b398b653)) = box27928_1_gram0_run0 := by decide +kernel

private theorem box27928_1_gram0_run : box27928_1_start.bind (run row27928Orientation.signs 3 0x2130b398b653) = box27928_1_gram0_run0 :=
  box27928_1_gram0_run0_eq

private def box27928_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram0_run0 0 0 1 6 (108183868477062) false).map Grid.toRows)
private def box27928_1_gram0_left : Option (Grid 12) := box27928_1_gram0_leftRows.map Grid.ofRows
private theorem box27928_1_gram0_left_eq : splitChild? row27928Orientation.signs box27928_1_gram0_run0 0 0 1 6 (108183868477062) false = box27928_1_gram0_left := by decide +kernel

private def box27928_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram0_run0 0 0 1 6 (108183868477062) true).map Grid.toRows)
private def box27928_1_gram0_right : Option (Grid 12) := box27928_1_gram0_rightRows.map Grid.ofRows
private theorem box27928_1_gram0_right_eq : splitChild? row27928Orientation.signs box27928_1_gram0_run0 0 0 1 6 (108183868477062) true = box27928_1_gram0_right := by decide +kernel

private theorem box27928_1_gram1_run : box27928_1_gram0_left.bind (run row27928Orientation.signs 0 0x0) = box27928_1_gram0_left :=
  run_from_zero row27928Orientation.signs 0 box27928_1_gram0_left

private def box27928_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram0_left 0 0 1 9 (112005162850217) false).map Grid.toRows)
private def box27928_1_gram1_left : Option (Grid 12) := box27928_1_gram1_leftRows.map Grid.ofRows
private theorem box27928_1_gram1_left_eq : splitChild? row27928Orientation.signs box27928_1_gram0_left 0 0 1 9 (112005162850217) false = box27928_1_gram1_left := by decide +kernel

private def box27928_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram0_left 0 0 1 9 (112005162850217) true).map Grid.toRows)
private def box27928_1_gram1_right : Option (Grid 12) := box27928_1_gram1_rightRows.map Grid.ofRows
private theorem box27928_1_gram1_right_eq : splitChild? row27928Orientation.signs box27928_1_gram0_left 0 0 1 9 (112005162850217) true = box27928_1_gram1_right := by decide +kernel

private def box27928_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram1_left.bind (run row27928Orientation.signs 2 0x82308091))).map Grid.toRows)
private def box27928_1_gram2_run0 : Option (Grid 12) := box27928_1_gram2_run0Rows.map Grid.ofRows
private theorem box27928_1_gram2_run0_eq : (box27928_1_gram1_left.bind (run row27928Orientation.signs 2 0x82308091)) = box27928_1_gram2_run0 := by decide +kernel

private theorem box27928_1_gram2_run : box27928_1_gram1_left.bind (run row27928Orientation.signs 2 0x82308091) = box27928_1_gram2_run0 :=
  box27928_1_gram2_run0_eq

private def box27928_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram2_run0 0 0 1 6 (61432301353351) false).map Grid.toRows)
private def box27928_1_gram2_left : Option (Grid 12) := box27928_1_gram2_leftRows.map Grid.ofRows
private theorem box27928_1_gram2_left_eq : splitChild? row27928Orientation.signs box27928_1_gram2_run0 0 0 1 6 (61432301353351) false = box27928_1_gram2_left := by decide +kernel

private def box27928_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram2_run0 0 0 1 6 (61432301353351) true).map Grid.toRows)
private def box27928_1_gram2_right : Option (Grid 12) := box27928_1_gram2_rightRows.map Grid.ofRows
private theorem box27928_1_gram2_right_eq : splitChild? row27928Orientation.signs box27928_1_gram2_run0 0 0 1 6 (61432301353351) true = box27928_1_gram2_right := by decide +kernel

private theorem box27928_1_gram3_run : box27928_1_gram2_left.bind (run row27928Orientation.signs 0 0x0) = box27928_1_gram2_left :=
  run_from_zero row27928Orientation.signs 0 box27928_1_gram2_left

private def box27928_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram2_left 0 0 1 9 (65744366799136) false).map Grid.toRows)
private def box27928_1_gram3_left : Option (Grid 12) := box27928_1_gram3_leftRows.map Grid.ofRows
private theorem box27928_1_gram3_left_eq : splitChild? row27928Orientation.signs box27928_1_gram2_left 0 0 1 9 (65744366799136) false = box27928_1_gram3_left := by decide +kernel

private def box27928_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram2_left 0 0 1 9 (65744366799136) true).map Grid.toRows)
private def box27928_1_gram3_right : Option (Grid 12) := box27928_1_gram3_rightRows.map Grid.ofRows
private theorem box27928_1_gram3_right_eq : splitChild? row27928Orientation.signs box27928_1_gram2_left 0 0 1 9 (65744366799136) true = box27928_1_gram3_right := by decide +kernel

private def box27928_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram3_left.bind (run row27928Orientation.signs 28 0xb386b653b386b653b386b653b386b653b386b653b386b6533210b386b6532190b386b6538691b386b653b398b986b6858563816386914391))).map Grid.toRows)
private def box27928_1_gram4_run0 : Option (Grid 12) := box27928_1_gram4_run0Rows.map Grid.ofRows
private theorem box27928_1_gram4_run0_eq : (box27928_1_gram3_left.bind (run row27928Orientation.signs 28 0xb386b653b386b653b386b653b386b653b386b653b386b6533210b386b6532190b386b6538691b386b653b398b986b6858563816386914391)) = box27928_1_gram4_run0 := by decide +kernel

private theorem box27928_1_gram4_run : box27928_1_gram3_left.bind (run row27928Orientation.signs 28 0xb386b653b386b653b386b653b386b653b386b653b386b6533210b386b6532190b386b6538691b386b653b398b986b6858563816386914391) = box27928_1_gram4_run0 :=
  box27928_1_gram4_run0_eq

private def box27928_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram4_run0 0 0 1 6 (38056517791495) false).map Grid.toRows)
private def box27928_1_gram4_left : Option (Grid 12) := box27928_1_gram4_leftRows.map Grid.ofRows
private theorem box27928_1_gram4_left_eq : splitChild? row27928Orientation.signs box27928_1_gram4_run0 0 0 1 6 (38056517791495) false = box27928_1_gram4_left := by decide +kernel

private def box27928_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram4_run0 0 0 1 6 (38056517791495) true).map Grid.toRows)
private def box27928_1_gram4_right : Option (Grid 12) := box27928_1_gram4_rightRows.map Grid.ofRows
private theorem box27928_1_gram4_right_eq : splitChild? row27928Orientation.signs box27928_1_gram4_run0 0 0 1 6 (38056517791495) true = box27928_1_gram4_right := by decide +kernel

private def box27928_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram4_left.bind (run row27928Orientation.signs 29 0x92404230942042b7b493b983b283908394a143a1809192618261326180616031213063b8b398b986a386a186b9838163b6538691536132616351))).map Grid.toRows)
private def box27928_1_gram5_run0 : Option (Grid 12) := box27928_1_gram5_run0Rows.map Grid.ofRows
private theorem box27928_1_gram5_run0_eq : (box27928_1_gram4_left.bind (run row27928Orientation.signs 29 0x92404230942042b7b493b983b283908394a143a1809192618261326180616031213063b8b398b986a386a186b9838163b6538691536132616351)) = box27928_1_gram5_run0 := by decide +kernel

private theorem box27928_1_gram5_run : box27928_1_gram4_left.bind (run row27928Orientation.signs 29 0x92404230942042b7b493b983b283908394a143a1809192618261326180616031213063b8b398b986a386a186b9838163b6538691536132616351) = box27928_1_gram5_run0 :=
  box27928_1_gram5_run0_eq

def box27928_1_gram5 : Tree 12 := .close 29 0x92404230942042b7b493b983b283908394a143a1809192618261326180616031213063b8b398b986a386a186b9838163b6538691536132616351
private theorem box27928_1_gram5_checked : box27928_1_gram5.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27928_1_gram5_run (by decide +kernel)

private def box27928_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram4_right.bind (run row27928Orientation.signs 30 0x9240942042b7b28390838261b49042903210b38680b3b983b083b65394a18691809192613261b0512190b386b186a1868163b6538691926150616031))).map Grid.toRows)
private def box27928_1_gram6_run0 : Option (Grid 12) := box27928_1_gram6_run0Rows.map Grid.ofRows
private theorem box27928_1_gram6_run0_eq : (box27928_1_gram4_right.bind (run row27928Orientation.signs 30 0x9240942042b7b28390838261b49042903210b38680b3b983b083b65394a18691809192613261b0512190b386b186a1868163b6538691926150616031)) = box27928_1_gram6_run0 := by decide +kernel

private theorem box27928_1_gram6_run : box27928_1_gram4_right.bind (run row27928Orientation.signs 30 0x9240942042b7b28390838261b49042903210b38680b3b983b083b65394a18691809192613261b0512190b386b186a1868163b6538691926150616031) = box27928_1_gram6_run0 :=
  box27928_1_gram6_run0_eq

def box27928_1_gram6 : Tree 12 := .close 30 0x9240942042b7b28390838261b49042903210b38680b3b983b083b65394a18691809192613261b0512190b386b186a1868163b6538691926150616031
private theorem box27928_1_gram6_checked : box27928_1_gram6.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27928_1_gram6_run (by decide +kernel)

def box27928_1_gram4 : Tree 12 := .split 28 0xb386b653b386b653b386b653b386b653b386b653b386b6533210b386b6532190b386b6538691b386b653b398b986b6858563816386914391 1 6 (38056517791495) box27928_1_gram5 box27928_1_gram6
private theorem box27928_1_gram4_checked : box27928_1_gram4.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box27928_1_gram4_run box27928_1_gram4_left_eq box27928_1_gram4_right_eq box27928_1_gram5_checked box27928_1_gram6_checked

private def box27928_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram3_right.bind (run row27928Orientation.signs 3 0x321021909031))).map Grid.toRows)
private def box27928_1_gram7_run0 : Option (Grid 12) := box27928_1_gram7_run0Rows.map Grid.ofRows
private theorem box27928_1_gram7_run0_eq : (box27928_1_gram3_right.bind (run row27928Orientation.signs 3 0x321021909031)) = box27928_1_gram7_run0 := by decide +kernel

private theorem box27928_1_gram7_run : box27928_1_gram3_right.bind (run row27928Orientation.signs 3 0x321021909031) = box27928_1_gram7_run0 :=
  box27928_1_gram7_run0_eq

private def box27928_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram7_run0 0 0 1 6 (38056517791495) false).map Grid.toRows)
private def box27928_1_gram7_left : Option (Grid 12) := box27928_1_gram7_leftRows.map Grid.ofRows
private theorem box27928_1_gram7_left_eq : splitChild? row27928Orientation.signs box27928_1_gram7_run0 0 0 1 6 (38056517791495) false = box27928_1_gram7_left := by decide +kernel

private def box27928_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram7_run0 0 0 1 6 (38056517791495) true).map Grid.toRows)
private def box27928_1_gram7_right : Option (Grid 12) := box27928_1_gram7_rightRows.map Grid.ofRows
private theorem box27928_1_gram7_right_eq : splitChild? row27928Orientation.signs box27928_1_gram7_run0 0 0 1 6 (38056517791495) true = box27928_1_gram7_right := by decide +kernel

private def box27928_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram7_left.bind (run row27928Orientation.signs 32 0x94a02130a0914091326194a021303210b398a096b986b685b065856394a1a031903160212130a396a386a186869381939163b653869153613261506163516031))).map Grid.toRows)
private def box27928_1_gram8_run0 : Option (Grid 12) := box27928_1_gram8_run0Rows.map Grid.ofRows
private theorem box27928_1_gram8_run0_eq : (box27928_1_gram7_left.bind (run row27928Orientation.signs 32 0x94a02130a0914091326194a021303210b398a096b986b685b065856394a1a031903160212130a396a386a186869381939163b653869153613261506163516031)) = box27928_1_gram8_run0 := by decide +kernel

private theorem box27928_1_gram8_run : box27928_1_gram7_left.bind (run row27928Orientation.signs 32 0x94a02130a0914091326194a021303210b398a096b986b685b065856394a1a031903160212130a396a386a186869381939163b653869153613261506163516031) = box27928_1_gram8_run0 :=
  box27928_1_gram8_run0_eq

private def box27928_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram8_run0 0 0 1 9 (86193217641622) false).map Grid.toRows)
private def box27928_1_gram8_left : Option (Grid 12) := box27928_1_gram8_leftRows.map Grid.ofRows
private theorem box27928_1_gram8_left_eq : splitChild? row27928Orientation.signs box27928_1_gram8_run0 0 0 1 9 (86193217641622) false = box27928_1_gram8_left := by decide +kernel

private def box27928_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram8_run0 0 0 1 9 (86193217641622) true).map Grid.toRows)
private def box27928_1_gram8_right : Option (Grid 12) := box27928_1_gram8_rightRows.map Grid.ofRows
private theorem box27928_1_gram8_right_eq : splitChild? row27928Orientation.signs box27928_1_gram8_run0 0 0 1 9 (86193217641622) true = box27928_1_gram8_right := by decide +kernel

private def box27928_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram8_left.bind (run row27928Orientation.signs 22 0x42b7b283429132919261826194a0b4902190b398b986b6858193b983b0838563869180914091926190313210))).map Grid.toRows)
private def box27928_1_gram9_run0 : Option (Grid 12) := box27928_1_gram9_run0Rows.map Grid.ofRows
private theorem box27928_1_gram9_run0_eq : (box27928_1_gram8_left.bind (run row27928Orientation.signs 22 0x42b7b283429132919261826194a0b4902190b398b986b6858193b983b0838563869180914091926190313210)) = box27928_1_gram9_run0 := by decide +kernel

private theorem box27928_1_gram9_run : box27928_1_gram8_left.bind (run row27928Orientation.signs 22 0x42b7b283429132919261826194a0b4902190b398b986b6858193b983b0838563869180914091926190313210) = box27928_1_gram9_run0 :=
  box27928_1_gram9_run0_eq

def box27928_1_gram9 : Tree 12 := .close 22 0x42b7b283429132919261826194a0b4902190b398b986b6858193b983b0838563869180914091926190313210
private theorem box27928_1_gram9_checked : box27928_1_gram9.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box27928_1_gram9_run (by decide +kernel)

private def box27928_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram8_right.bind (run row27928Orientation.signs 3 0x316561936391))).map Grid.toRows)
private def box27928_1_gram10_run0 : Option (Grid 12) := box27928_1_gram10_run0Rows.map Grid.ofRows
private theorem box27928_1_gram10_run0_eq : (box27928_1_gram8_right.bind (run row27928Orientation.signs 3 0x316561936391)) = box27928_1_gram10_run0 := by decide +kernel

private theorem box27928_1_gram10_run : box27928_1_gram8_right.bind (run row27928Orientation.signs 3 0x316561936391) = box27928_1_gram10_run0 :=
  box27928_1_gram10_run0_eq

def box27928_1_gram10 : Tree 12 := .close 3 0x316561936391
private theorem box27928_1_gram10_checked : box27928_1_gram10.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box27928_1_gram10_run (by decide +kernel)

def box27928_1_gram8 : Tree 12 := .split 32 0x94a02130a0914091326194a021303210b398a096b986b685b065856394a1a031903160212130a396a386a186869381939163b653869153613261506163516031 1 9 (86193217641622) box27928_1_gram9 box27928_1_gram10
private theorem box27928_1_gram8_checked : box27928_1_gram8.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box27928_1_gram8_run box27928_1_gram8_left_eq box27928_1_gram8_right_eq box27928_1_gram9_checked box27928_1_gram10_checked

private theorem box27928_1_gram11_run : box27928_1_gram7_right.bind (run row27928Orientation.signs 0 0x0) = box27928_1_gram7_right :=
  run_from_zero row27928Orientation.signs 0 box27928_1_gram7_right

private def box27928_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram7_right 0 0 1 9 (88874764824676) false).map Grid.toRows)
private def box27928_1_gram11_left : Option (Grid 12) := box27928_1_gram11_leftRows.map Grid.ofRows
private theorem box27928_1_gram11_left_eq : splitChild? row27928Orientation.signs box27928_1_gram7_right 0 0 1 9 (88874764824676) false = box27928_1_gram11_left := by decide +kernel

private def box27928_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram7_right 0 0 1 9 (88874764824676) true).map Grid.toRows)
private def box27928_1_gram11_right : Option (Grid 12) := box27928_1_gram11_rightRows.map Grid.ofRows
private theorem box27928_1_gram11_right_eq : splitChild? row27928Orientation.signs box27928_1_gram7_right 0 0 1 9 (88874764824676) true = box27928_1_gram11_right := by decide +kernel

private def box27928_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram11_left.bind (run row27928Orientation.signs 32 0x81748764716471927182847287427642849142919481648164a884b742b787328491b490b94032107364b983b2837392764264914391829142913291b381b05194a04290219097403210b186b68573827082a062409185618261506197416031602194a0849063a9a296a38684937182a06294a143a18691a391a29182913291a0918091a081926121903210a1968193b083a06280916091a2819261903160212190))).map Grid.toRows)
private def box27928_1_gram12_run0 : Option (Grid 12) := box27928_1_gram12_run0Rows.map Grid.ofRows
private theorem box27928_1_gram12_run0_eq : (box27928_1_gram11_left.bind (run row27928Orientation.signs 32 0x81748764716471927182847287427642849142919481648164a884b742b787328491b490b94032107364b983b2837392764264914391829142913291b381b05194a04290219097403210b186b68573827082a062409185618261506197416031602194a0849063a9a296a38684937182a06294a143a18691a391a29182913291a0918091a081926121903210a1968193b083a06280916091a2819261903160212190)) = box27928_1_gram12_run0 := by decide +kernel

private def box27928_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram12_run0.bind (run row27928Orientation.signs 32 0x81748764716471927182847287427642849142919481648164a884b742b787328491b490b94032107364b983b2837392764264914391829142913291b381b05194a04290219097403210b186b68573827082a0624091856182615061974160316021))).map Grid.toRows)
private def box27928_1_gram12_run32 : Option (Grid 12) := box27928_1_gram12_run32Rows.map Grid.ofRows
private theorem box27928_1_gram12_run32_eq : (box27928_1_gram12_run0.bind (run row27928Orientation.signs 32 0x81748764716471927182847287427642849142919481648164a884b742b787328491b490b94032107364b983b2837392764264914391829142913291b381b05194a04290219097403210b186b68573827082a0624091856182615061974160316021)) = box27928_1_gram12_run32 := by decide +kernel

private def box27928_1_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram12_run32.bind (run row27928Orientation.signs 17 0x81748764716471927182847287427642849142919481648164a884b742b787328491))).map Grid.toRows)
private def box27928_1_gram12_run64 : Option (Grid 12) := box27928_1_gram12_run64Rows.map Grid.ofRows
private theorem box27928_1_gram12_run64_eq : (box27928_1_gram12_run32.bind (run row27928Orientation.signs 17 0x81748764716471927182847287427642849142919481648164a884b742b787328491)) = box27928_1_gram12_run64 := by decide +kernel

private theorem box27928_1_gram12_run : box27928_1_gram11_left.bind (run row27928Orientation.signs 81 0x81748764716471927182847287427642849142919481648164a884b742b787328491b490b94032107364b983b2837392764264914391829142913291b381b05194a04290219097403210b186b68573827082a062409185618261506197416031602194a0849063a9a296a38684937182a06294a143a18691a391a29182913291a0918091a081926121903210a1968193b083a06280916091a2819261903160212190) = box27928_1_gram12_run64 :=
  run_from_eq row27928Orientation.signs 32 49 0x81748764716471927182847287427642849142919481648164a884b742b787328491b490b94032107364b983b2837392764264914391829142913291b381b05194a04290219097403210b186b68573827082a062409185618261506197416031602194a0849063a9a296a38684937182a06294a143a18691a391a29182913291a0918091a081926121903210a1968193b083a06280916091a2819261903160212190 box27928_1_gram12_run0_eq (run_from_eq row27928Orientation.signs 32 17 0x81748764716471927182847287427642849142919481648164a884b742b787328491b490b94032107364b983b2837392764264914391829142913291b381b05194a04290219097403210b186b68573827082a0624091856182615061974160316021 box27928_1_gram12_run32_eq (box27928_1_gram12_run64_eq))

def box27928_1_gram12 : Tree 12 := .close 81 0x81748764716471927182847287427642849142919481648164a884b742b787328491b490b94032107364b983b2837392764264914391829142913291b381b05194a04290219097403210b186b68573827082a062409185618261506197416031602194a0849063a9a296a38684937182a06294a143a18691a391a29182913291a0918091a081926121903210a1968193b083a06280916091a2819261903160212190
private theorem box27928_1_gram12_checked : box27928_1_gram12.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box27928_1_gram12_run (by decide +kernel)

private def box27928_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram11_right.bind (run row27928Orientation.signs 32 0x6473764373926392738243918291329197419231762194a02130321071a481937182a762a162a0627642913264918291429132919231602194a021303210a296a062329192616031602121303210a29681932193a2913291926190312190))).map Grid.toRows)
private def box27928_1_gram13_run0 : Option (Grid 12) := box27928_1_gram13_run0Rows.map Grid.ofRows
private theorem box27928_1_gram13_run0_eq : (box27928_1_gram11_right.bind (run row27928Orientation.signs 32 0x6473764373926392738243918291329197419231762194a02130321071a481937182a762a162a0627642913264918291429132919231602194a021303210a296a062329192616031602121303210a29681932193a2913291926190312190)) = box27928_1_gram13_run0 := by decide +kernel

private def box27928_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram13_run0.bind (run row27928Orientation.signs 15 0x6473764373926392738243918291329197419231762194a02130321071a4))).map Grid.toRows)
private def box27928_1_gram13_run32 : Option (Grid 12) := box27928_1_gram13_run32Rows.map Grid.ofRows
private theorem box27928_1_gram13_run32_eq : (box27928_1_gram13_run0.bind (run row27928Orientation.signs 15 0x6473764373926392738243918291329197419231762194a02130321071a4)) = box27928_1_gram13_run32 := by decide +kernel

private theorem box27928_1_gram13_run : box27928_1_gram11_right.bind (run row27928Orientation.signs 47 0x6473764373926392738243918291329197419231762194a02130321071a481937182a762a162a0627642913264918291429132919231602194a021303210a296a062329192616031602121303210a29681932193a2913291926190312190) = box27928_1_gram13_run32 :=
  run_from_eq row27928Orientation.signs 32 15 0x6473764373926392738243918291329197419231762194a02130321071a481937182a762a162a0627642913264918291429132919231602194a021303210a296a062329192616031602121303210a29681932193a2913291926190312190 box27928_1_gram13_run0_eq (box27928_1_gram13_run32_eq)

def box27928_1_gram13 : Tree 12 := .close 47 0x6473764373926392738243918291329197419231762194a02130321071a481937182a762a162a0627642913264918291429132919231602194a021303210a296a062329192616031602121303210a29681932193a2913291926190312190
private theorem box27928_1_gram13_checked : box27928_1_gram13.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box27928_1_gram13_run (by decide +kernel)

def box27928_1_gram11 : Tree 12 := .split 0 0x0 1 9 (88874764824676) box27928_1_gram12 box27928_1_gram13
private theorem box27928_1_gram11_checked : box27928_1_gram11.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box27928_1_gram11_run box27928_1_gram11_left_eq box27928_1_gram11_right_eq box27928_1_gram12_checked box27928_1_gram13_checked

def box27928_1_gram7 : Tree 12 := .split 3 0x321021909031 1 6 (38056517791495) box27928_1_gram8 box27928_1_gram11
private theorem box27928_1_gram7_checked : box27928_1_gram7.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box27928_1_gram7_run box27928_1_gram7_left_eq box27928_1_gram7_right_eq box27928_1_gram8_checked box27928_1_gram11_checked

def box27928_1_gram3 : Tree 12 := .split 0 0x0 1 9 (65744366799136) box27928_1_gram4 box27928_1_gram7
private theorem box27928_1_gram3_checked : box27928_1_gram3.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box27928_1_gram3_run box27928_1_gram3_left_eq box27928_1_gram3_right_eq box27928_1_gram4_checked box27928_1_gram7_checked

private theorem box27928_1_gram14_run : box27928_1_gram2_right.bind (run row27928Orientation.signs 0 0x0) = box27928_1_gram2_right :=
  run_from_zero row27928Orientation.signs 0 box27928_1_gram2_right

private def box27928_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram2_right 0 0 1 9 (65744366799136) false).map Grid.toRows)
private def box27928_1_gram14_left : Option (Grid 12) := box27928_1_gram14_leftRows.map Grid.ofRows
private theorem box27928_1_gram14_left_eq : splitChild? row27928Orientation.signs box27928_1_gram2_right 0 0 1 9 (65744366799136) false = box27928_1_gram14_left := by decide +kernel

private def box27928_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram2_right 0 0 1 9 (65744366799136) true).map Grid.toRows)
private def box27928_1_gram14_right : Option (Grid 12) := box27928_1_gram14_rightRows.map Grid.ofRows
private theorem box27928_1_gram14_right_eq : splitChild? row27928Orientation.signs box27928_1_gram2_right 0 0 1 9 (65744366799136) true = box27928_1_gram14_right := by decide +kernel

private theorem box27928_1_gram15_run : box27928_1_gram14_left.bind (run row27928Orientation.signs 0 0x0) = box27928_1_gram14_left :=
  run_from_zero row27928Orientation.signs 0 box27928_1_gram14_left

private def box27928_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram14_left 0 0 1 6 (84808084915206) false).map Grid.toRows)
private def box27928_1_gram15_left : Option (Grid 12) := box27928_1_gram15_leftRows.map Grid.ofRows
private theorem box27928_1_gram15_left_eq : splitChild? row27928Orientation.signs box27928_1_gram14_left 0 0 1 6 (84808084915206) false = box27928_1_gram15_left := by decide +kernel

private def box27928_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram14_left 0 0 1 6 (84808084915206) true).map Grid.toRows)
private def box27928_1_gram15_right : Option (Grid 12) := box27928_1_gram15_rightRows.map Grid.ofRows
private theorem box27928_1_gram15_right_eq : splitChild? row27928Orientation.signs box27928_1_gram14_left 0 0 1 6 (84808084915206) true = box27928_1_gram15_right := by decide +kernel

private def box27928_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram15_left.bind (run row27928Orientation.signs 2 0xa1966031))).map Grid.toRows)
private def box27928_1_gram16_run0 : Option (Grid 12) := box27928_1_gram16_run0Rows.map Grid.ofRows
private theorem box27928_1_gram16_run0_eq : (box27928_1_gram15_left.bind (run row27928Orientation.signs 2 0xa1966031)) = box27928_1_gram16_run0 := by decide +kernel

private theorem box27928_1_gram16_run : box27928_1_gram15_left.bind (run row27928Orientation.signs 2 0xa1966031) = box27928_1_gram16_run0 :=
  box27928_1_gram16_run0_eq

private def box27928_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram16_run0 0 0 1 9 (42613968773595) false).map Grid.toRows)
private def box27928_1_gram16_left : Option (Grid 12) := box27928_1_gram16_leftRows.map Grid.ofRows
private theorem box27928_1_gram16_left_eq : splitChild? row27928Orientation.signs box27928_1_gram16_run0 0 0 1 9 (42613968773595) false = box27928_1_gram16_left := by decide +kernel

private def box27928_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram16_run0 0 0 1 9 (42613968773595) true).map Grid.toRows)
private def box27928_1_gram16_right : Option (Grid 12) := box27928_1_gram16_rightRows.map Grid.ofRows
private theorem box27928_1_gram16_right_eq : splitChild? row27928Orientation.signs box27928_1_gram16_run0 0 0 1 9 (42613968773595) true = box27928_1_gram16_right := by decide +kernel

private def box27928_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram16_left.bind (run row27928Orientation.signs 32 0x42b7b2838291429194a0b4903210b398b986b983b0839083b653a09180914091b051a0312190b398b986b186b983b65394a18691a391506163b8b398a196b986b685819385638691))).map Grid.toRows)
private def box27928_1_gram17_run0 : Option (Grid 12) := box27928_1_gram17_run0Rows.map Grid.ofRows
private theorem box27928_1_gram17_run0_eq : (box27928_1_gram16_left.bind (run row27928Orientation.signs 32 0x42b7b2838291429194a0b4903210b398b986b983b0839083b653a09180914091b051a0312190b398b986b186b983b65394a18691a391506163b8b398a196b986b685819385638691)) = box27928_1_gram17_run0 := by decide +kernel

private def box27928_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram17_run0.bind (run row27928Orientation.signs 4 0x42b7b28382914291))).map Grid.toRows)
private def box27928_1_gram17_run32 : Option (Grid 12) := box27928_1_gram17_run32Rows.map Grid.ofRows
private theorem box27928_1_gram17_run32_eq : (box27928_1_gram17_run0.bind (run row27928Orientation.signs 4 0x42b7b28382914291)) = box27928_1_gram17_run32 := by decide +kernel

private theorem box27928_1_gram17_run : box27928_1_gram16_left.bind (run row27928Orientation.signs 36 0x42b7b2838291429194a0b4903210b398b986b983b0839083b653a09180914091b051a0312190b398b986b186b983b65394a18691a391506163b8b398a196b986b685819385638691) = box27928_1_gram17_run32 :=
  run_from_eq row27928Orientation.signs 32 4 0x42b7b2838291429194a0b4903210b398b986b983b0839083b653a09180914091b051a0312190b398b986b186b983b65394a18691a391506163b8b398a196b986b685819385638691 box27928_1_gram17_run0_eq (box27928_1_gram17_run32_eq)

def box27928_1_gram17 : Tree 12 := .close 36 0x42b7b2838291429194a0b4903210b398b986b983b0839083b653a09180914091b051a0312190b398b986b186b983b65394a18691a391506163b8b398a196b986b685819385638691
private theorem box27928_1_gram17_checked : box27928_1_gram17.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box27928_1_gram17_run (by decide +kernel)

private def box27928_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram16_right.bind (run row27928Orientation.signs 32 0x96a49481648194a064a884b78764b4728472a062764287328491649182914291926194a0b490219042b7a296b2747364b28390837382b472764264918291429180914091b251b051734194a0b4902190321042b74091926152615061b05194a0b4902190b186b685b983b28390837182a0624391829132918091609140915061b051852194a021903210a296b986b386b186b6859083a06280916091409185619261852194a02190a29684939083a0628691439182918091409192615261506194a02190a2968193b083a06294a1a29180916091926190312190))).map Grid.toRows)
private def box27928_1_gram18_run0 : Option (Grid 12) := box27928_1_gram18_run0Rows.map Grid.ofRows
private theorem box27928_1_gram18_run0_eq : (box27928_1_gram16_right.bind (run row27928Orientation.signs 32 0x96a49481648194a064a884b78764b4728472a062764287328491649182914291926194a0b490219042b7a296b2747364b28390837382b472764264918291429180914091b251b051734194a0b4902190321042b74091926152615061b05194a0b4902190b186b685b983b28390837182a0624391829132918091609140915061b051852194a021903210a296b986b386b186b6859083a06280916091409185619261852194a02190a29684939083a0628691439182918091409192615261506194a02190a2968193b083a06294a1a29180916091926190312190)) = box27928_1_gram18_run0 := by decide +kernel

private def box27928_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram18_run0.bind (run row27928Orientation.signs 32 0x96a49481648194a064a884b78764b4728472a062764287328491649182914291926194a0b490219042b7a296b2747364b28390837382b472764264918291429180914091b251b051734194a0b4902190321042b74091926152615061b05194a0b4902190b186b685b983b28390837182a0624391829132918091609140915061b051852194a021903210a296b986b386b186b6859083a0628091))).map Grid.toRows)
private def box27928_1_gram18_run32 : Option (Grid 12) := box27928_1_gram18_run32Rows.map Grid.ofRows
private theorem box27928_1_gram18_run32_eq : (box27928_1_gram18_run0.bind (run row27928Orientation.signs 32 0x96a49481648194a064a884b78764b4728472a062764287328491649182914291926194a0b490219042b7a296b2747364b28390837382b472764264918291429180914091b251b051734194a0b4902190321042b74091926152615061b05194a0b4902190b186b685b983b28390837182a0624391829132918091609140915061b051852194a021903210a296b986b386b186b6859083a0628091)) = box27928_1_gram18_run32 := by decide +kernel

private def box27928_1_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram18_run32.bind (run row27928Orientation.signs 32 0x96a49481648194a064a884b78764b4728472a062764287328491649182914291926194a0b490219042b7a296b2747364b28390837382b472764264918291429180914091b251b051734194a0b4902190321042b7409192615261))).map Grid.toRows)
private def box27928_1_gram18_run64 : Option (Grid 12) := box27928_1_gram18_run64Rows.map Grid.ofRows
private theorem box27928_1_gram18_run64_eq : (box27928_1_gram18_run32.bind (run row27928Orientation.signs 32 0x96a49481648194a064a884b78764b4728472a062764287328491649182914291926194a0b490219042b7a296b2747364b28390837382b472764264918291429180914091b251b051734194a0b4902190321042b7409192615261)) = box27928_1_gram18_run64 := by decide +kernel

private def box27928_1_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram18_run64.bind (run row27928Orientation.signs 13 0x96a49481648194a064a884b78764b4728472a062764287328491))).map Grid.toRows)
private def box27928_1_gram18_run96 : Option (Grid 12) := box27928_1_gram18_run96Rows.map Grid.ofRows
private theorem box27928_1_gram18_run96_eq : (box27928_1_gram18_run64.bind (run row27928Orientation.signs 13 0x96a49481648194a064a884b78764b4728472a062764287328491)) = box27928_1_gram18_run96 := by decide +kernel

private theorem box27928_1_gram18_run : box27928_1_gram16_right.bind (run row27928Orientation.signs 109 0x96a49481648194a064a884b78764b4728472a062764287328491649182914291926194a0b490219042b7a296b2747364b28390837382b472764264918291429180914091b251b051734194a0b4902190321042b74091926152615061b05194a0b4902190b186b685b983b28390837182a0624391829132918091609140915061b051852194a021903210a296b986b386b186b6859083a06280916091409185619261852194a02190a29684939083a0628691439182918091409192615261506194a02190a2968193b083a06294a1a29180916091926190312190) = box27928_1_gram18_run96 :=
  run_from_eq row27928Orientation.signs 32 77 0x96a49481648194a064a884b78764b4728472a062764287328491649182914291926194a0b490219042b7a296b2747364b28390837382b472764264918291429180914091b251b051734194a0b4902190321042b74091926152615061b05194a0b4902190b186b685b983b28390837182a0624391829132918091609140915061b051852194a021903210a296b986b386b186b6859083a06280916091409185619261852194a02190a29684939083a0628691439182918091409192615261506194a02190a2968193b083a06294a1a29180916091926190312190 box27928_1_gram18_run0_eq (run_from_eq row27928Orientation.signs 32 45 0x96a49481648194a064a884b78764b4728472a062764287328491649182914291926194a0b490219042b7a296b2747364b28390837382b472764264918291429180914091b251b051734194a0b4902190321042b74091926152615061b05194a0b4902190b186b685b983b28390837182a0624391829132918091609140915061b051852194a021903210a296b986b386b186b6859083a0628091 box27928_1_gram18_run32_eq (run_from_eq row27928Orientation.signs 32 13 0x96a49481648194a064a884b78764b4728472a062764287328491649182914291926194a0b490219042b7a296b2747364b28390837382b472764264918291429180914091b251b051734194a0b4902190321042b7409192615261 box27928_1_gram18_run64_eq (box27928_1_gram18_run96_eq)))

def box27928_1_gram18 : Tree 12 := .close 109 0x96a49481648194a064a884b78764b4728472a062764287328491649182914291926194a0b490219042b7a296b2747364b28390837382b472764264918291429180914091b251b051734194a0b4902190321042b74091926152615061b05194a0b4902190b186b685b983b28390837182a0624391829132918091609140915061b051852194a021903210a296b986b386b186b6859083a06280916091409185619261852194a02190a29684939083a0628691439182918091409192615261506194a02190a2968193b083a06294a1a29180916091926190312190
private theorem box27928_1_gram18_checked : box27928_1_gram18.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box27928_1_gram18_run (by decide +kernel)

def box27928_1_gram16 : Tree 12 := .split 2 0xa1966031 1 9 (42613968773595) box27928_1_gram17 box27928_1_gram18
private theorem box27928_1_gram16_checked : box27928_1_gram16.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box27928_1_gram16_run box27928_1_gram16_left_eq box27928_1_gram16_right_eq box27928_1_gram17_checked box27928_1_gram18_checked

private def box27928_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram15_right.bind (run row27928Orientation.signs 2 0xa1966031))).map Grid.toRows)
private def box27928_1_gram19_run0 : Option (Grid 12) := box27928_1_gram19_run0Rows.map Grid.ofRows
private theorem box27928_1_gram19_run0_eq : (box27928_1_gram15_right.bind (run row27928Orientation.signs 2 0xa1966031)) = box27928_1_gram19_run0 := by decide +kernel

private theorem box27928_1_gram19_run : box27928_1_gram15_right.bind (run row27928Orientation.signs 2 0xa1966031) = box27928_1_gram19_run0 :=
  box27928_1_gram19_run0_eq

private def box27928_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram19_run0 0 0 1 9 (42613968773595) false).map Grid.toRows)
private def box27928_1_gram19_left : Option (Grid 12) := box27928_1_gram19_leftRows.map Grid.ofRows
private theorem box27928_1_gram19_left_eq : splitChild? row27928Orientation.signs box27928_1_gram19_run0 0 0 1 9 (42613968773595) false = box27928_1_gram19_left := by decide +kernel

private def box27928_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram19_run0 0 0 1 9 (42613968773595) true).map Grid.toRows)
private def box27928_1_gram19_right : Option (Grid 12) := box27928_1_gram19_rightRows.map Grid.ofRows
private theorem box27928_1_gram19_right_eq : splitChild? row27928Orientation.signs box27928_1_gram19_run0 0 0 1 9 (42613968773595) true = box27928_1_gram19_right := by decide +kernel

private def box27928_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram19_left.bind (run row27928Orientation.signs 32 0xb386b983b0839083b653b091809194a02190b986b386b186b9839083b653a062b386b653b386b653b386b653a296b386b653b386b653b386b653b386b653b386b653b386b685608385638691a091809185618193a0628691a29192612190))).map Grid.toRows)
private def box27928_1_gram20_run0 : Option (Grid 12) := box27928_1_gram20_run0Rows.map Grid.ofRows
private theorem box27928_1_gram20_run0_eq : (box27928_1_gram19_left.bind (run row27928Orientation.signs 32 0xb386b983b0839083b653b091809194a02190b986b386b186b9839083b653a062b386b653b386b653b386b653a296b386b653b386b653b386b653b386b653b386b653b386b685608385638691a091809185618193a0628691a29192612190)) = box27928_1_gram20_run0 := by decide +kernel

private def box27928_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram20_run0.bind (run row27928Orientation.signs 15 0xb386b983b0839083b653b091809194a02190b986b386b186b9839083b653))).map Grid.toRows)
private def box27928_1_gram20_run32 : Option (Grid 12) := box27928_1_gram20_run32Rows.map Grid.ofRows
private theorem box27928_1_gram20_run32_eq : (box27928_1_gram20_run0.bind (run row27928Orientation.signs 15 0xb386b983b0839083b653b091809194a02190b986b386b186b9839083b653)) = box27928_1_gram20_run32 := by decide +kernel

private theorem box27928_1_gram20_run : box27928_1_gram19_left.bind (run row27928Orientation.signs 47 0xb386b983b0839083b653b091809194a02190b986b386b186b9839083b653a062b386b653b386b653b386b653a296b386b653b386b653b386b653b386b653b386b653b386b685608385638691a091809185618193a0628691a29192612190) = box27928_1_gram20_run32 :=
  run_from_eq row27928Orientation.signs 32 15 0xb386b983b0839083b653b091809194a02190b986b386b186b9839083b653a062b386b653b386b653b386b653a296b386b653b386b653b386b653b386b653b386b653b386b685608385638691a091809185618193a0628691a29192612190 box27928_1_gram20_run0_eq (box27928_1_gram20_run32_eq)

private def box27928_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram20_run32 0 0 1 6 (96495976696134) false).map Grid.toRows)
private def box27928_1_gram20_left : Option (Grid 12) := box27928_1_gram20_leftRows.map Grid.ofRows
private theorem box27928_1_gram20_left_eq : splitChild? row27928Orientation.signs box27928_1_gram20_run32 0 0 1 6 (96495976696134) false = box27928_1_gram20_left := by decide +kernel

private def box27928_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram20_run32 0 0 1 6 (96495976696134) true).map Grid.toRows)
private def box27928_1_gram20_right : Option (Grid 12) := box27928_1_gram20_rightRows.map Grid.ofRows
private theorem box27928_1_gram20_right_eq : splitChild? row27928Orientation.signs box27928_1_gram20_run32 0 0 1 6 (96495976696134) true = box27928_1_gram20_right := by decide +kernel

private def box27928_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram20_left.bind (run row27928Orientation.signs 14 0xa941942194a042b7a196b253a062429153619261526132616031b490))).map Grid.toRows)
private def box27928_1_gram21_run0 : Option (Grid 12) := box27928_1_gram21_run0Rows.map Grid.ofRows
private theorem box27928_1_gram21_run0_eq : (box27928_1_gram20_left.bind (run row27928Orientation.signs 14 0xa941942194a042b7a196b253a062429153619261526132616031b490)) = box27928_1_gram21_run0 := by decide +kernel

private theorem box27928_1_gram21_run : box27928_1_gram20_left.bind (run row27928Orientation.signs 14 0xa941942194a042b7a196b253a062429153619261526132616031b490) = box27928_1_gram21_run0 :=
  box27928_1_gram21_run0_eq

def box27928_1_gram21 : Tree 12 := .close 14 0xa941942194a042b7a196b253a062429153619261526132616031b490
private theorem box27928_1_gram21_checked : box27928_1_gram21.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box27928_1_gram21_run (by decide +kernel)

private def box27928_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram20_right.bind (run row27928Orientation.signs 9 0x9421942042b7b2534291536152613261b490))).map Grid.toRows)
private def box27928_1_gram22_run0 : Option (Grid 12) := box27928_1_gram22_run0Rows.map Grid.ofRows
private theorem box27928_1_gram22_run0_eq : (box27928_1_gram20_right.bind (run row27928Orientation.signs 9 0x9421942042b7b2534291536152613261b490)) = box27928_1_gram22_run0 := by decide +kernel

private theorem box27928_1_gram22_run : box27928_1_gram20_right.bind (run row27928Orientation.signs 9 0x9421942042b7b2534291536152613261b490) = box27928_1_gram22_run0 :=
  box27928_1_gram22_run0_eq

def box27928_1_gram22 : Tree 12 := .close 9 0x9421942042b7b2534291536152613261b490
private theorem box27928_1_gram22_checked : box27928_1_gram22.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box27928_1_gram22_run (by decide +kernel)

def box27928_1_gram20 : Tree 12 := .split 47 0xb386b983b0839083b653b091809194a02190b986b386b186b9839083b653a062b386b653b386b653b386b653a296b386b653b386b653b386b653b386b653b386b653b386b685608385638691a091809185618193a0628691a29192612190 1 6 (96495976696134) box27928_1_gram21 box27928_1_gram22
private theorem box27928_1_gram20_checked : box27928_1_gram20.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box27928_1_gram20_run box27928_1_gram20_left_eq box27928_1_gram20_right_eq box27928_1_gram21_checked box27928_1_gram22_checked

private def box27928_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram19_right.bind (run row27928Orientation.signs 32 0x42b7b283b463b6536491439182914291326194a0b386b685a0628691409185618621852194a02190a29681935263a0626391a291829132916091926190312190))).map Grid.toRows)
private def box27928_1_gram23_run0 : Option (Grid 12) := box27928_1_gram23_run0Rows.map Grid.ofRows
private theorem box27928_1_gram23_run0_eq : (box27928_1_gram19_right.bind (run row27928Orientation.signs 32 0x42b7b283b463b6536491439182914291326194a0b386b685a0628691409185618621852194a02190a29681935263a0626391a291829132916091926190312190)) = box27928_1_gram23_run0 := by decide +kernel

private theorem box27928_1_gram23_run : box27928_1_gram19_right.bind (run row27928Orientation.signs 32 0x42b7b283b463b6536491439182914291326194a0b386b685a0628691409185618621852194a02190a29681935263a0626391a291829132916091926190312190) = box27928_1_gram23_run0 :=
  box27928_1_gram23_run0_eq

def box27928_1_gram23 : Tree 12 := .close 32 0x42b7b283b463b6536491439182914291326194a0b386b685a0628691409185618621852194a02190a29681935263a0626391a291829132916091926190312190
private theorem box27928_1_gram23_checked : box27928_1_gram23.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box27928_1_gram23_run (by decide +kernel)

def box27928_1_gram19 : Tree 12 := .split 2 0xa1966031 1 9 (42613968773595) box27928_1_gram20 box27928_1_gram23
private theorem box27928_1_gram19_checked : box27928_1_gram19.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box27928_1_gram19_run box27928_1_gram19_left_eq box27928_1_gram19_right_eq box27928_1_gram20_checked box27928_1_gram23_checked

def box27928_1_gram15 : Tree 12 := .split 0 0x0 1 6 (84808084915206) box27928_1_gram16 box27928_1_gram19
private theorem box27928_1_gram15_checked : box27928_1_gram15.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box27928_1_gram15_run box27928_1_gram15_left_eq box27928_1_gram15_right_eq box27928_1_gram16_checked box27928_1_gram19_checked

private def box27928_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram14_right.bind (run row27928Orientation.signs 5 0xa2912190a19681939031))).map Grid.toRows)
private def box27928_1_gram24_run0 : Option (Grid 12) := box27928_1_gram24_run0Rows.map Grid.ofRows
private theorem box27928_1_gram24_run0_eq : (box27928_1_gram14_right.bind (run row27928Orientation.signs 5 0xa2912190a19681939031)) = box27928_1_gram24_run0 := by decide +kernel

private theorem box27928_1_gram24_run : box27928_1_gram14_right.bind (run row27928Orientation.signs 5 0xa2912190a19681939031) = box27928_1_gram24_run0 :=
  box27928_1_gram24_run0_eq

private def box27928_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram24_run0 0 0 1 6 (84808084915206) false).map Grid.toRows)
private def box27928_1_gram24_left : Option (Grid 12) := box27928_1_gram24_leftRows.map Grid.ofRows
private theorem box27928_1_gram24_left_eq : splitChild? row27928Orientation.signs box27928_1_gram24_run0 0 0 1 6 (84808084915206) false = box27928_1_gram24_left := by decide +kernel

private def box27928_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram24_run0 0 0 1 6 (84808084915206) true).map Grid.toRows)
private def box27928_1_gram24_right : Option (Grid 12) := box27928_1_gram24_rightRows.map Grid.ofRows
private theorem box27928_1_gram24_right_eq : splitChild? row27928Orientation.signs box27928_1_gram24_run0 0 0 1 6 (84808084915206) true = box27928_1_gram24_right := by decide +kernel

private def box27928_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram24_left.bind (run row27928Orientation.signs 4 0xa062a29692616031))).map Grid.toRows)
private def box27928_1_gram25_run0 : Option (Grid 12) := box27928_1_gram25_run0Rows.map Grid.ofRows
private theorem box27928_1_gram25_run0_eq : (box27928_1_gram24_left.bind (run row27928Orientation.signs 4 0xa062a29692616031)) = box27928_1_gram25_run0 := by decide +kernel

private theorem box27928_1_gram25_run : box27928_1_gram24_left.bind (run row27928Orientation.signs 4 0xa062a29692616031) = box27928_1_gram25_run0 :=
  box27928_1_gram25_run0_eq

private def box27928_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram25_run0 0 0 1 9 (88874764824676) false).map Grid.toRows)
private def box27928_1_gram25_left : Option (Grid 12) := box27928_1_gram25_leftRows.map Grid.ofRows
private theorem box27928_1_gram25_left_eq : splitChild? row27928Orientation.signs box27928_1_gram25_run0 0 0 1 9 (88874764824676) false = box27928_1_gram25_left := by decide +kernel

private def box27928_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram25_run0 0 0 1 9 (88874764824676) true).map Grid.toRows)
private def box27928_1_gram25_right : Option (Grid 12) := box27928_1_gram25_rightRows.map Grid.ofRows
private theorem box27928_1_gram25_right_eq : splitChild? row27928Orientation.signs box27928_1_gram25_run0 0 0 1 9 (88874764824676) true = box27928_1_gram25_right := by decide +kernel

private def box27928_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram25_left.bind (run row27928Orientation.signs 30 0x42b7b283b463b653649143918291429194a0b386b685a0628691409185618621852194a021903210a296819352638691639182913291926190312190))).map Grid.toRows)
private def box27928_1_gram26_run0 : Option (Grid 12) := box27928_1_gram26_run0Rows.map Grid.ofRows
private theorem box27928_1_gram26_run0_eq : (box27928_1_gram25_left.bind (run row27928Orientation.signs 30 0x42b7b283b463b653649143918291429194a0b386b685a0628691409185618621852194a021903210a296819352638691639182913291926190312190)) = box27928_1_gram26_run0 := by decide +kernel

private theorem box27928_1_gram26_run : box27928_1_gram25_left.bind (run row27928Orientation.signs 30 0x42b7b283b463b653649143918291429194a0b386b685a0628691409185618621852194a021903210a296819352638691639182913291926190312190) = box27928_1_gram26_run0 :=
  box27928_1_gram26_run0_eq

def box27928_1_gram26 : Tree 12 := .close 30 0x42b7b283b463b653649143918291429194a0b386b685a0628691409185618621852194a021903210a296819352638691639182913291926190312190
private theorem box27928_1_gram26_checked : box27928_1_gram26.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box27928_1_gram26_run (by decide +kernel)

private def box27928_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram25_right.bind (run row27928Orientation.signs 3 0x321021963291))).map Grid.toRows)
private def box27928_1_gram27_run0 : Option (Grid 12) := box27928_1_gram27_run0Rows.map Grid.ofRows
private theorem box27928_1_gram27_run0_eq : (box27928_1_gram25_right.bind (run row27928Orientation.signs 3 0x321021963291)) = box27928_1_gram27_run0 := by decide +kernel

private theorem box27928_1_gram27_run : box27928_1_gram25_right.bind (run row27928Orientation.signs 3 0x321021963291) = box27928_1_gram27_run0 :=
  box27928_1_gram27_run0_eq

def box27928_1_gram27 : Tree 12 := .close 3 0x321021963291
private theorem box27928_1_gram27_checked : box27928_1_gram27.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box27928_1_gram27_run (by decide +kernel)

def box27928_1_gram25 : Tree 12 := .split 4 0xa062a29692616031 1 9 (88874764824676) box27928_1_gram26 box27928_1_gram27
private theorem box27928_1_gram25_checked : box27928_1_gram25.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box27928_1_gram25_run box27928_1_gram25_left_eq box27928_1_gram25_right_eq box27928_1_gram26_checked box27928_1_gram27_checked

private def box27928_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram24_right.bind (run row27928Orientation.signs 2 0x92102196))).map Grid.toRows)
private def box27928_1_gram28_run0 : Option (Grid 12) := box27928_1_gram28_run0Rows.map Grid.ofRows
private theorem box27928_1_gram28_run0_eq : (box27928_1_gram24_right.bind (run row27928Orientation.signs 2 0x92102196)) = box27928_1_gram28_run0 := by decide +kernel

private theorem box27928_1_gram28_run : box27928_1_gram24_right.bind (run row27928Orientation.signs 2 0x92102196) = box27928_1_gram28_run0 :=
  box27928_1_gram28_run0_eq

def box27928_1_gram28 : Tree 12 := .close 2 0x92102196
private theorem box27928_1_gram28_checked : box27928_1_gram28.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box27928_1_gram28_run (by decide +kernel)

def box27928_1_gram24 : Tree 12 := .split 5 0xa2912190a19681939031 1 6 (84808084915206) box27928_1_gram25 box27928_1_gram28
private theorem box27928_1_gram24_checked : box27928_1_gram24.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box27928_1_gram24_run box27928_1_gram24_left_eq box27928_1_gram24_right_eq box27928_1_gram25_checked box27928_1_gram28_checked

def box27928_1_gram14 : Tree 12 := .split 0 0x0 1 9 (65744366799136) box27928_1_gram15 box27928_1_gram24
private theorem box27928_1_gram14_checked : box27928_1_gram14.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27928_1_gram14_run box27928_1_gram14_left_eq box27928_1_gram14_right_eq box27928_1_gram15_checked box27928_1_gram24_checked

def box27928_1_gram2 : Tree 12 := .split 2 0x82308091 1 6 (61432301353351) box27928_1_gram3 box27928_1_gram14
private theorem box27928_1_gram2_checked : box27928_1_gram2.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27928_1_gram2_run box27928_1_gram2_left_eq box27928_1_gram2_right_eq box27928_1_gram3_checked box27928_1_gram14_checked

private theorem box27928_1_gram29_run : box27928_1_gram1_right.bind (run row27928Orientation.signs 0 0x0) = box27928_1_gram1_right :=
  run_from_zero row27928Orientation.signs 0 box27928_1_gram1_right

private def box27928_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram1_right 0 0 1 6 (61432301353351) false).map Grid.toRows)
private def box27928_1_gram29_left : Option (Grid 12) := box27928_1_gram29_leftRows.map Grid.ofRows
private theorem box27928_1_gram29_left_eq : splitChild? row27928Orientation.signs box27928_1_gram1_right 0 0 1 6 (61432301353351) false = box27928_1_gram29_left := by decide +kernel

private def box27928_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram1_right 0 0 1 6 (61432301353351) true).map Grid.toRows)
private def box27928_1_gram29_right : Option (Grid 12) := box27928_1_gram29_rightRows.map Grid.ofRows
private theorem box27928_1_gram29_right_eq : splitChild? row27928Orientation.signs box27928_1_gram1_right 0 0 1 6 (61432301353351) true = box27928_1_gram29_right := by decide +kernel

private def box27928_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram29_left.bind (run row27928Orientation.signs 2 0x21606031))).map Grid.toRows)
private def box27928_1_gram30_run0 : Option (Grid 12) := box27928_1_gram30_run0Rows.map Grid.ofRows
private theorem box27928_1_gram30_run0_eq : (box27928_1_gram29_left.bind (run row27928Orientation.signs 2 0x21606031)) = box27928_1_gram30_run0 := by decide +kernel

private theorem box27928_1_gram30_run : box27928_1_gram29_left.bind (run row27928Orientation.signs 2 0x21606031) = box27928_1_gram30_run0 :=
  box27928_1_gram30_run0_eq

private def box27928_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram30_run0 0 0 1 9 (158265958901298) false).map Grid.toRows)
private def box27928_1_gram30_left : Option (Grid 12) := box27928_1_gram30_leftRows.map Grid.ofRows
private theorem box27928_1_gram30_left_eq : splitChild? row27928Orientation.signs box27928_1_gram30_run0 0 0 1 9 (158265958901298) false = box27928_1_gram30_left := by decide +kernel

private def box27928_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram30_run0 0 0 1 9 (158265958901298) true).map Grid.toRows)
private def box27928_1_gram30_right : Option (Grid 12) := box27928_1_gram30_rightRows.map Grid.ofRows
private theorem box27928_1_gram30_right_eq : splitChild? row27928Orientation.signs box27928_1_gram30_run0 0 0 1 9 (158265958901298) true = box27928_1_gram30_right := by decide +kernel

private def box27928_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram30_left.bind (run row27928Orientation.signs 5 0x91323210219332102190))).map Grid.toRows)
private def box27928_1_gram31_run0 : Option (Grid 12) := box27928_1_gram31_run0Rows.map Grid.ofRows
private theorem box27928_1_gram31_run0_eq : (box27928_1_gram30_left.bind (run row27928Orientation.signs 5 0x91323210219332102190)) = box27928_1_gram31_run0 := by decide +kernel

private theorem box27928_1_gram31_run : box27928_1_gram30_left.bind (run row27928Orientation.signs 5 0x91323210219332102190) = box27928_1_gram31_run0 :=
  box27928_1_gram31_run0_eq

def box27928_1_gram31 : Tree 12 := .close 5 0x91323210219332102190
private theorem box27928_1_gram31_checked : box27928_1_gram31.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box27928_1_gram31_run (by decide +kernel)

private def box27928_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram30_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531))).map Grid.toRows)
private def box27928_1_gram32_run0 : Option (Grid 12) := box27928_1_gram32_run0Rows.map Grid.ofRows
private theorem box27928_1_gram32_run0_eq : (box27928_1_gram30_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531)) = box27928_1_gram32_run0 := by decide +kernel

private theorem box27928_1_gram32_run : box27928_1_gram30_right.bind (run row27928Orientation.signs 6 0x321032a62196a395a2959531) = box27928_1_gram32_run0 :=
  box27928_1_gram32_run0_eq

def box27928_1_gram32 : Tree 12 := .close 6 0x321032a62196a395a2959531
private theorem box27928_1_gram32_checked : box27928_1_gram32.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box27928_1_gram32_run (by decide +kernel)

def box27928_1_gram30 : Tree 12 := .split 2 0x21606031 1 9 (158265958901298) box27928_1_gram31 box27928_1_gram32
private theorem box27928_1_gram30_checked : box27928_1_gram30.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram29_left = true :=
  Tree.checkToFrom_split_eq box27928_1_gram30_run box27928_1_gram30_left_eq box27928_1_gram30_right_eq box27928_1_gram31_checked box27928_1_gram32_checked

private def box27928_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram29_right.bind (run row27928Orientation.signs 6 0x923121902130321021969163))).map Grid.toRows)
private def box27928_1_gram33_run0 : Option (Grid 12) := box27928_1_gram33_run0Rows.map Grid.ofRows
private theorem box27928_1_gram33_run0_eq : (box27928_1_gram29_right.bind (run row27928Orientation.signs 6 0x923121902130321021969163)) = box27928_1_gram33_run0 := by decide +kernel

private theorem box27928_1_gram33_run : box27928_1_gram29_right.bind (run row27928Orientation.signs 6 0x923121902130321021969163) = box27928_1_gram33_run0 :=
  box27928_1_gram33_run0_eq

def box27928_1_gram33 : Tree 12 := .close 6 0x923121902130321021969163
private theorem box27928_1_gram33_checked : box27928_1_gram33.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box27928_1_gram33_run (by decide +kernel)

def box27928_1_gram29 : Tree 12 := .split 0 0x0 1 6 (61432301353351) box27928_1_gram30 box27928_1_gram33
private theorem box27928_1_gram29_checked : box27928_1_gram29.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27928_1_gram29_run box27928_1_gram29_left_eq box27928_1_gram29_right_eq box27928_1_gram30_checked box27928_1_gram33_checked

def box27928_1_gram1 : Tree 12 := .split 0 0x0 1 9 (112005162850217) box27928_1_gram2 box27928_1_gram29
private theorem box27928_1_gram1_checked : box27928_1_gram1.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27928_1_gram1_run box27928_1_gram1_left_eq box27928_1_gram1_right_eq box27928_1_gram2_checked box27928_1_gram29_checked

private def box27928_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram0_right.bind (run row27928Orientation.signs 32 0x84636491862194a084a9a06294a0a296a0628291436192616021219094a6a29661929162a2919261526164312190a1966192916221908230916221902130321021969162))).map Grid.toRows)
private def box27928_1_gram34_run0 : Option (Grid 12) := box27928_1_gram34_run0Rows.map Grid.ofRows
private theorem box27928_1_gram34_run0_eq : (box27928_1_gram0_right.bind (run row27928Orientation.signs 32 0x84636491862194a084a9a06294a0a296a0628291436192616021219094a6a29661929162a2919261526164312190a1966192916221908230916221902130321021969162)) = box27928_1_gram34_run0 := by decide +kernel

private def box27928_1_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram34_run0.bind (run row27928Orientation.signs 2 0x84636491))).map Grid.toRows)
private def box27928_1_gram34_run32 : Option (Grid 12) := box27928_1_gram34_run32Rows.map Grid.ofRows
private theorem box27928_1_gram34_run32_eq : (box27928_1_gram34_run0.bind (run row27928Orientation.signs 2 0x84636491)) = box27928_1_gram34_run32 := by decide +kernel

private theorem box27928_1_gram34_run : box27928_1_gram0_right.bind (run row27928Orientation.signs 34 0x84636491862194a084a9a06294a0a296a0628291436192616021219094a6a29661929162a2919261526164312190a1966192916221908230916221902130321021969162) = box27928_1_gram34_run32 :=
  run_from_eq row27928Orientation.signs 32 2 0x84636491862194a084a9a06294a0a296a0628291436192616021219094a6a29661929162a2919261526164312190a1966192916221908230916221902130321021969162 box27928_1_gram34_run0_eq (box27928_1_gram34_run32_eq)

private def box27928_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram34_run32 0 0 1 9 (37595560421736) false).map Grid.toRows)
private def box27928_1_gram34_left : Option (Grid 12) := box27928_1_gram34_leftRows.map Grid.ofRows
private theorem box27928_1_gram34_left_eq : splitChild? row27928Orientation.signs box27928_1_gram34_run32 0 0 1 9 (37595560421736) false = box27928_1_gram34_left := by decide +kernel

private def box27928_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_1_gram34_run32 0 0 1 9 (37595560421736) true).map Grid.toRows)
private def box27928_1_gram34_right : Option (Grid 12) := box27928_1_gram34_rightRows.map Grid.ofRows
private theorem box27928_1_gram34_right_eq : splitChild? row27928Orientation.signs box27928_1_gram34_run32 0 0 1 9 (37595560421736) true = box27928_1_gram34_right := by decide +kernel

private def box27928_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram34_left.bind (run row27928Orientation.signs 28 0x42b7b486b283b6538491649194a03210b386b653a0628621532121903210b398a2968193b953619260928291429192615261903195212190))).map Grid.toRows)
private def box27928_1_gram35_run0 : Option (Grid 12) := box27928_1_gram35_run0Rows.map Grid.ofRows
private theorem box27928_1_gram35_run0_eq : (box27928_1_gram34_left.bind (run row27928Orientation.signs 28 0x42b7b486b283b6538491649194a03210b386b653a0628621532121903210b398a2968193b953619260928291429192615261903195212190)) = box27928_1_gram35_run0 := by decide +kernel

private theorem box27928_1_gram35_run : box27928_1_gram34_left.bind (run row27928Orientation.signs 28 0x42b7b486b283b6538491649194a03210b386b653a0628621532121903210b398a2968193b953619260928291429192615261903195212190) = box27928_1_gram35_run0 :=
  box27928_1_gram35_run0_eq

def box27928_1_gram35 : Tree 12 := .close 28 0x42b7b486b283b6538491649194a03210b386b653a0628621532121903210b398a2968193b953619260928291429192615261903195212190
private theorem box27928_1_gram35_checked : box27928_1_gram35.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram34_left = true :=
  Tree.checkToFrom_close_eq box27928_1_gram35_run (by decide +kernel)

private def box27928_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_1_gram34_right.bind (run row27928Orientation.signs 4 0x3210219632912190))).map Grid.toRows)
private def box27928_1_gram36_run0 : Option (Grid 12) := box27928_1_gram36_run0Rows.map Grid.ofRows
private theorem box27928_1_gram36_run0_eq : (box27928_1_gram34_right.bind (run row27928Orientation.signs 4 0x3210219632912190)) = box27928_1_gram36_run0 := by decide +kernel

private theorem box27928_1_gram36_run : box27928_1_gram34_right.bind (run row27928Orientation.signs 4 0x3210219632912190) = box27928_1_gram36_run0 :=
  box27928_1_gram36_run0_eq

def box27928_1_gram36 : Tree 12 := .close 4 0x3210219632912190
private theorem box27928_1_gram36_checked : box27928_1_gram36.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram34_right = true :=
  Tree.checkToFrom_close_eq box27928_1_gram36_run (by decide +kernel)

def box27928_1_gram34 : Tree 12 := .split 34 0x84636491862194a084a9a06294a0a296a0628291436192616021219094a6a29661929162a2919261526164312190a1966192916221908230916221902130321021969162 1 9 (37595560421736) box27928_1_gram35 box27928_1_gram36
private theorem box27928_1_gram34_checked : box27928_1_gram34.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27928_1_gram34_run box27928_1_gram34_left_eq box27928_1_gram34_right_eq box27928_1_gram35_checked box27928_1_gram36_checked

def box27928_1_gram0 : Tree 12 := .split 3 0x2130b398b653 1 6 (108183868477062) box27928_1_gram1 box27928_1_gram34
private theorem box27928_1_gram0_checked : box27928_1_gram0.checkToFrom row27928Orientation.signs (fun _ => false) box27928_1_start = true :=
  Tree.checkToFrom_split_eq box27928_1_gram0_run box27928_1_gram0_left_eq box27928_1_gram0_right_eq box27928_1_gram1_checked box27928_1_gram34_checked

def box27928_1 : CoherenceTree 12 := .box box27928_1_gram0

theorem box27928_1_checked : box27928_1.withAngles row27928Pattern row27928Orientation.signs row27928Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27928Pattern) (s := row27928Orientation.signs) (cuts := row27928Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27928_1_gram0)
    box27928_1_start_eq box27928_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
