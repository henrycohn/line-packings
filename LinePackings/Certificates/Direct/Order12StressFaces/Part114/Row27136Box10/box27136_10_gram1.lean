module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Box10.Bounds

/-! # Gram checks for row 27136 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27136_10_gram1_run : box27136_10_gram0_left.bind (run row27136Orientation.signs 0 0x0) = box27136_10_gram0_left :=
  run_from_zero row27136Orientation.signs 0 box27136_10_gram0_left

private def box27136_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram0_left 0 0 4 7 (-113566346330308) false).map Grid.toRows)
private def box27136_10_gram1_left : Option (Grid 12) := box27136_10_gram1_leftRows.map Grid.ofRows
private theorem box27136_10_gram1_left_eq : splitChild? row27136Orientation.signs box27136_10_gram0_left 0 0 4 7 (-113566346330308) false = box27136_10_gram1_left := by decide +kernel

private def box27136_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram0_left 0 0 4 7 (-113566346330308) true).map Grid.toRows)
private def box27136_10_gram1_right : Option (Grid 12) := box27136_10_gram1_rightRows.map Grid.ofRows
private theorem box27136_10_gram1_right_eq : splitChild? row27136Orientation.signs box27136_10_gram0_left 0 0 4 7 (-113566346330308) true = box27136_10_gram1_right := by decide +kernel

private def box27136_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram1_left.bind (run row27136Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box27136_10_gram2_run0 : Option (Grid 12) := box27136_10_gram2_run0Rows.map Grid.ofRows
private theorem box27136_10_gram2_run0_eq : (box27136_10_gram1_left.bind (run row27136Orientation.signs 1 0x97a4)) = box27136_10_gram2_run0 := by decide +kernel

private theorem box27136_10_gram2_run : box27136_10_gram1_left.bind (run row27136Orientation.signs 1 0x97a4) = box27136_10_gram2_run0 :=
  box27136_10_gram2_run0_eq

def box27136_10_gram2 : Tree 12 := .close 1 0x97a4
private theorem box27136_10_gram2_checked : box27136_10_gram2.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram2_run (by decide +kernel)

private theorem box27136_10_gram3_run : box27136_10_gram1_right.bind (run row27136Orientation.signs 0 0x0) = box27136_10_gram1_right :=
  run_from_zero row27136Orientation.signs 0 box27136_10_gram1_right

private def box27136_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram1_right 0 0 3 7 (73411554828950) false).map Grid.toRows)
private def box27136_10_gram3_left : Option (Grid 12) := box27136_10_gram3_leftRows.map Grid.ofRows
private theorem box27136_10_gram3_left_eq : splitChild? row27136Orientation.signs box27136_10_gram1_right 0 0 3 7 (73411554828950) false = box27136_10_gram3_left := by decide +kernel

private def box27136_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram1_right 0 0 3 7 (73411554828950) true).map Grid.toRows)
private def box27136_10_gram3_right : Option (Grid 12) := box27136_10_gram3_rightRows.map Grid.ofRows
private theorem box27136_10_gram3_right_eq : splitChild? row27136Orientation.signs box27136_10_gram1_right 0 0 3 7 (73411554828950) true = box27136_10_gram3_right := by decide +kernel

private def box27136_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram3_left.bind (run row27136Orientation.signs 4 0xa37575a375bab7a3))).map Grid.toRows)
private def box27136_10_gram4_run0 : Option (Grid 12) := box27136_10_gram4_run0Rows.map Grid.ofRows
private theorem box27136_10_gram4_run0_eq : (box27136_10_gram3_left.bind (run row27136Orientation.signs 4 0xa37575a375bab7a3)) = box27136_10_gram4_run0 := by decide +kernel

private theorem box27136_10_gram4_run : box27136_10_gram3_left.bind (run row27136Orientation.signs 4 0xa37575a375bab7a3) = box27136_10_gram4_run0 :=
  box27136_10_gram4_run0_eq

def box27136_10_gram4 : Tree 12 := .close 4 0xa37575a375bab7a3
private theorem box27136_10_gram4_checked : box27136_10_gram4.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram4_run (by decide +kernel)

private theorem box27136_10_gram5_run : box27136_10_gram3_right.bind (run row27136Orientation.signs 0 0x0) = box27136_10_gram3_right :=
  run_from_zero row27136Orientation.signs 0 box27136_10_gram3_right

private def box27136_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram3_right 0 0 4 7 (-68986032597279) false).map Grid.toRows)
private def box27136_10_gram5_left : Option (Grid 12) := box27136_10_gram5_leftRows.map Grid.ofRows
private theorem box27136_10_gram5_left_eq : splitChild? row27136Orientation.signs box27136_10_gram3_right 0 0 4 7 (-68986032597279) false = box27136_10_gram5_left := by decide +kernel

private def box27136_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram3_right 0 0 4 7 (-68986032597279) true).map Grid.toRows)
private def box27136_10_gram5_right : Option (Grid 12) := box27136_10_gram5_rightRows.map Grid.ofRows
private theorem box27136_10_gram5_right_eq : splitChild? row27136Orientation.signs box27136_10_gram3_right 0 0 4 7 (-68986032597279) true = box27136_10_gram5_right := by decide +kernel

private def box27136_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram5_left.bind (run row27136Orientation.signs 8 0xb051b198b9a3649771a4a1947194a974))).map Grid.toRows)
private def box27136_10_gram6_run0 : Option (Grid 12) := box27136_10_gram6_run0Rows.map Grid.ofRows
private theorem box27136_10_gram6_run0_eq : (box27136_10_gram5_left.bind (run row27136Orientation.signs 8 0xb051b198b9a3649771a4a1947194a974)) = box27136_10_gram6_run0 := by decide +kernel

private theorem box27136_10_gram6_run : box27136_10_gram5_left.bind (run row27136Orientation.signs 8 0xb051b198b9a3649771a4a1947194a974) = box27136_10_gram6_run0 :=
  box27136_10_gram6_run0_eq

private def box27136_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram6_run0 0 0 3 7 (95818242043254) false).map Grid.toRows)
private def box27136_10_gram6_left : Option (Grid 12) := box27136_10_gram6_leftRows.map Grid.ofRows
private theorem box27136_10_gram6_left_eq : splitChild? row27136Orientation.signs box27136_10_gram6_run0 0 0 3 7 (95818242043254) false = box27136_10_gram6_left := by decide +kernel

private def box27136_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram6_run0 0 0 3 7 (95818242043254) true).map Grid.toRows)
private def box27136_10_gram6_right : Option (Grid 12) := box27136_10_gram6_rightRows.map Grid.ofRows
private theorem box27136_10_gram6_right_eq : splitChild? row27136Orientation.signs box27136_10_gram6_run0 0 0 3 7 (95818242043254) true = box27136_10_gram6_right := by decide +kernel

private def box27136_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram6_left.bind (run row27136Orientation.signs 5 0xa973938797a4a9739371))).map Grid.toRows)
private def box27136_10_gram7_run0 : Option (Grid 12) := box27136_10_gram7_run0Rows.map Grid.ofRows
private theorem box27136_10_gram7_run0_eq : (box27136_10_gram6_left.bind (run row27136Orientation.signs 5 0xa973938797a4a9739371)) = box27136_10_gram7_run0 := by decide +kernel

private theorem box27136_10_gram7_run : box27136_10_gram6_left.bind (run row27136Orientation.signs 5 0xa973938797a4a9739371) = box27136_10_gram7_run0 :=
  box27136_10_gram7_run0_eq

def box27136_10_gram7 : Tree 12 := .close 5 0xa973938797a4a9739371
private theorem box27136_10_gram7_checked : box27136_10_gram7.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram7_run (by decide +kernel)

private def box27136_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram6_right.bind (run row27136Orientation.signs 5 0x90438043937484738273))).map Grid.toRows)
private def box27136_10_gram8_run0 : Option (Grid 12) := box27136_10_gram8_run0Rows.map Grid.ofRows
private theorem box27136_10_gram8_run0_eq : (box27136_10_gram6_right.bind (run row27136Orientation.signs 5 0x90438043937484738273)) = box27136_10_gram8_run0 := by decide +kernel

private theorem box27136_10_gram8_run : box27136_10_gram6_right.bind (run row27136Orientation.signs 5 0x90438043937484738273) = box27136_10_gram8_run0 :=
  box27136_10_gram8_run0_eq

private def box27136_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram8_run0 0 0 4 7 (-91276189463794) false).map Grid.toRows)
private def box27136_10_gram8_left : Option (Grid 12) := box27136_10_gram8_leftRows.map Grid.ofRows
private theorem box27136_10_gram8_left_eq : splitChild? row27136Orientation.signs box27136_10_gram8_run0 0 0 4 7 (-91276189463794) false = box27136_10_gram8_left := by decide +kernel

private def box27136_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram8_run0 0 0 4 7 (-91276189463794) true).map Grid.toRows)
private def box27136_10_gram8_right : Option (Grid 12) := box27136_10_gram8_rightRows.map Grid.ofRows
private theorem box27136_10_gram8_right_eq : splitChild? row27136Orientation.signs box27136_10_gram8_run0 0 0 4 7 (-91276189463794) true = box27136_10_gram8_right := by decide +kernel

private def box27136_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram8_left.bind (run row27136Orientation.signs 29 0x706276a960a9a69770a4a974a0749074a6b3769260729271a04170412190218063a9a697a09797a471a4639471947094a9749374907480737043))).map Grid.toRows)
private def box27136_10_gram9_run0 : Option (Grid 12) := box27136_10_gram9_run0Rows.map Grid.ofRows
private theorem box27136_10_gram9_run0_eq : (box27136_10_gram8_left.bind (run row27136Orientation.signs 29 0x706276a960a9a69770a4a974a0749074a6b3769260729271a04170412190218063a9a697a09797a471a4639471947094a9749374907480737043)) = box27136_10_gram9_run0 := by decide +kernel

private theorem box27136_10_gram9_run : box27136_10_gram8_left.bind (run row27136Orientation.signs 29 0x706276a960a9a69770a4a974a0749074a6b3769260729271a04170412190218063a9a697a09797a471a4639471947094a9749374907480737043) = box27136_10_gram9_run0 :=
  box27136_10_gram9_run0_eq

def box27136_10_gram9 : Tree 12 := .close 29 0x706276a960a9a69770a4a974a0749074a6b3769260729271a04170412190218063a9a697a09797a471a4639471947094a9749374907480737043
private theorem box27136_10_gram9_checked : box27136_10_gram9.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram9_run (by decide +kernel)

private def box27136_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram8_right.bind (run row27136Orientation.signs 5 0xa041a17471a4a194a974))).map Grid.toRows)
private def box27136_10_gram10_run0 : Option (Grid 12) := box27136_10_gram10_run0Rows.map Grid.ofRows
private theorem box27136_10_gram10_run0_eq : (box27136_10_gram8_right.bind (run row27136Orientation.signs 5 0xa041a17471a4a194a974)) = box27136_10_gram10_run0 := by decide +kernel

private theorem box27136_10_gram10_run : box27136_10_gram8_right.bind (run row27136Orientation.signs 5 0xa041a17471a4a194a974) = box27136_10_gram10_run0 :=
  box27136_10_gram10_run0_eq

private def box27136_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram10_run0 0 0 3 7 (107021585650406) false).map Grid.toRows)
private def box27136_10_gram10_left : Option (Grid 12) := box27136_10_gram10_leftRows.map Grid.ofRows
private theorem box27136_10_gram10_left_eq : splitChild? row27136Orientation.signs box27136_10_gram10_run0 0 0 3 7 (107021585650406) false = box27136_10_gram10_left := by decide +kernel

private def box27136_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram10_run0 0 0 3 7 (107021585650406) true).map Grid.toRows)
private def box27136_10_gram10_right : Option (Grid 12) := box27136_10_gram10_rightRows.map Grid.ofRows
private theorem box27136_10_gram10_right_eq : splitChild? row27136Orientation.signs box27136_10_gram10_run0 0 0 3 7 (107021585650406) true = box27136_10_gram10_right := by decide +kernel

private def box27136_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram10_left.bind (run row27136Orientation.signs 23 0xba90a94090bab0a9b0a770a4a974a0749074b7a397a3704397819371ba51a3417041b198b1a5a174b78381737143))).map Grid.toRows)
private def box27136_10_gram11_run0 : Option (Grid 12) := box27136_10_gram11_run0Rows.map Grid.ofRows
private theorem box27136_10_gram11_run0_eq : (box27136_10_gram10_left.bind (run row27136Orientation.signs 23 0xba90a94090bab0a9b0a770a4a974a0749074b7a397a3704397819371ba51a3417041b198b1a5a174b78381737143)) = box27136_10_gram11_run0 := by decide +kernel

private theorem box27136_10_gram11_run : box27136_10_gram10_left.bind (run row27136Orientation.signs 23 0xba90a94090bab0a9b0a770a4a974a0749074b7a397a3704397819371ba51a3417041b198b1a5a174b78381737143) = box27136_10_gram11_run0 :=
  box27136_10_gram11_run0_eq

def box27136_10_gram11 : Tree 12 := .close 23 0xba90a94090bab0a9b0a770a4a974a0749074b7a397a3704397819371ba51a3417041b198b1a5a174b78381737143
private theorem box27136_10_gram11_checked : box27136_10_gram11.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram11_run (by decide +kernel)

private def box27136_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram10_right.bind (run row27136Orientation.signs 1 0xb783))).map Grid.toRows)
private def box27136_10_gram12_run0 : Option (Grid 12) := box27136_10_gram12_run0Rows.map Grid.ofRows
private theorem box27136_10_gram12_run0_eq : (box27136_10_gram10_right.bind (run row27136Orientation.signs 1 0xb783)) = box27136_10_gram12_run0 := by decide +kernel

private theorem box27136_10_gram12_run : box27136_10_gram10_right.bind (run row27136Orientation.signs 1 0xb783) = box27136_10_gram12_run0 :=
  box27136_10_gram12_run0_eq

private def box27136_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram12_run0 0 0 4 7 (-80131111030537) false).map Grid.toRows)
private def box27136_10_gram12_left : Option (Grid 12) := box27136_10_gram12_leftRows.map Grid.ofRows
private theorem box27136_10_gram12_left_eq : splitChild? row27136Orientation.signs box27136_10_gram12_run0 0 0 4 7 (-80131111030537) false = box27136_10_gram12_left := by decide +kernel

private def box27136_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram12_run0 0 0 4 7 (-80131111030537) true).map Grid.toRows)
private def box27136_10_gram12_right : Option (Grid 12) := box27136_10_gram12_rightRows.map Grid.ofRows
private theorem box27136_10_gram12_right_eq : splitChild? row27136Orientation.signs box27136_10_gram12_run0 0 0 4 7 (-80131111030537) true = box27136_10_gram12_right := by decide +kernel

private def box27136_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram12_left.bind (run row27136Orientation.signs 32 0xb7a9a9b897b8b9a8a8b7ba97b7a3b732a891b740324032bab0a942a7b296a274a2b3b9a3ba53978192714271a3414231b4a021903270b498b296927670a4a974a1749174a0749074b9a38173b073769292712190218097a471a470a471947094a9749374a074907480737043))).map Grid.toRows)
private def box27136_10_gram13_run0 : Option (Grid 12) := box27136_10_gram13_run0Rows.map Grid.ofRows
private theorem box27136_10_gram13_run0_eq : (box27136_10_gram12_left.bind (run row27136Orientation.signs 32 0xb7a9a9b897b8b9a8a8b7ba97b7a3b732a891b740324032bab0a942a7b296a274a2b3b9a3ba53978192714271a3414231b4a021903270b498b296927670a4a974a1749174a0749074b9a38173b073769292712190218097a471a470a471947094a9749374a074907480737043)) = box27136_10_gram13_run0 := by decide +kernel

private def box27136_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram13_run0.bind (run row27136Orientation.signs 22 0xb7a9a9b897b8b9a8a8b7ba97b7a3b732a891b740324032bab0a942a7b296a274a2b3b9a3ba53978192714271))).map Grid.toRows)
private def box27136_10_gram13_run32 : Option (Grid 12) := box27136_10_gram13_run32Rows.map Grid.ofRows
private theorem box27136_10_gram13_run32_eq : (box27136_10_gram13_run0.bind (run row27136Orientation.signs 22 0xb7a9a9b897b8b9a8a8b7ba97b7a3b732a891b740324032bab0a942a7b296a274a2b3b9a3ba53978192714271)) = box27136_10_gram13_run32 := by decide +kernel

private theorem box27136_10_gram13_run : box27136_10_gram12_left.bind (run row27136Orientation.signs 54 0xb7a9a9b897b8b9a8a8b7ba97b7a3b732a891b740324032bab0a942a7b296a274a2b3b9a3ba53978192714271a3414231b4a021903270b498b296927670a4a974a1749174a0749074b9a38173b073769292712190218097a471a470a471947094a9749374a074907480737043) = box27136_10_gram13_run32 :=
  run_from_eq row27136Orientation.signs 32 22 0xb7a9a9b897b8b9a8a8b7ba97b7a3b732a891b740324032bab0a942a7b296a274a2b3b9a3ba53978192714271a3414231b4a021903270b498b296927670a4a974a1749174a0749074b9a38173b073769292712190218097a471a470a471947094a9749374a074907480737043 box27136_10_gram13_run0_eq (box27136_10_gram13_run32_eq)

def box27136_10_gram13 : Tree 12 := .close 54 0xb7a9a9b897b8b9a8a8b7ba97b7a3b732a891b740324032bab0a942a7b296a274a2b3b9a3ba53978192714271a3414231b4a021903270b498b296927670a4a974a1749174a0749074b9a38173b073769292712190218097a471a470a471947094a9749374a074907480737043
private theorem box27136_10_gram13_checked : box27136_10_gram13.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram13_run (by decide +kernel)

private def box27136_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram12_right.bind (run row27136Orientation.signs 25 0xa970a94090ba70bab7a9b0a9b0a770a4a974a0749074b9a3b7a370439781ba51a3417041b198b1a571a4a174917481737143))).map Grid.toRows)
private def box27136_10_gram14_run0 : Option (Grid 12) := box27136_10_gram14_run0Rows.map Grid.ofRows
private theorem box27136_10_gram14_run0_eq : (box27136_10_gram12_right.bind (run row27136Orientation.signs 25 0xa970a94090ba70bab7a9b0a9b0a770a4a974a0749074b9a3b7a370439781ba51a3417041b198b1a571a4a174917481737143)) = box27136_10_gram14_run0 := by decide +kernel

private theorem box27136_10_gram14_run : box27136_10_gram12_right.bind (run row27136Orientation.signs 25 0xa970a94090ba70bab7a9b0a9b0a770a4a974a0749074b9a3b7a370439781ba51a3417041b198b1a571a4a174917481737143) = box27136_10_gram14_run0 :=
  box27136_10_gram14_run0_eq

def box27136_10_gram14 : Tree 12 := .close 25 0xa970a94090ba70bab7a9b0a9b0a770a4a974a0749074b9a3b7a370439781ba51a3417041b198b1a571a4a174917481737143
private theorem box27136_10_gram14_checked : box27136_10_gram14.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box27136_10_gram14_run (by decide +kernel)

def box27136_10_gram12 : Tree 12 := .split 1 0xb783 4 7 (-80131111030537) box27136_10_gram13 box27136_10_gram14
private theorem box27136_10_gram12_checked : box27136_10_gram12.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram12_run box27136_10_gram12_left_eq box27136_10_gram12_right_eq box27136_10_gram13_checked box27136_10_gram14_checked

def box27136_10_gram10 : Tree 12 := .split 5 0xa041a17471a4a194a974 3 7 (107021585650406) box27136_10_gram11 box27136_10_gram12
private theorem box27136_10_gram10_checked : box27136_10_gram10.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram10_run box27136_10_gram10_left_eq box27136_10_gram10_right_eq box27136_10_gram11_checked box27136_10_gram12_checked

def box27136_10_gram8 : Tree 12 := .split 5 0x90438043937484738273 4 7 (-91276189463794) box27136_10_gram9 box27136_10_gram10
private theorem box27136_10_gram8_checked : box27136_10_gram8.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram8_run box27136_10_gram8_left_eq box27136_10_gram8_right_eq box27136_10_gram9_checked box27136_10_gram10_checked

def box27136_10_gram6 : Tree 12 := .split 8 0xb051b198b9a3649771a4a1947194a974 3 7 (95818242043254) box27136_10_gram7 box27136_10_gram8
private theorem box27136_10_gram6_checked : box27136_10_gram6.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box27136_10_gram6_run box27136_10_gram6_left_eq box27136_10_gram6_right_eq box27136_10_gram7_checked box27136_10_gram8_checked

private def box27136_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram5_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974))).map Grid.toRows)
private def box27136_10_gram15_run0 : Option (Grid 12) := box27136_10_gram15_run0Rows.map Grid.ofRows
private theorem box27136_10_gram15_run0_eq : (box27136_10_gram5_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974)) = box27136_10_gram15_run0 := by decide +kernel

private theorem box27136_10_gram15_run : box27136_10_gram5_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974) = box27136_10_gram15_run0 :=
  box27136_10_gram15_run0_eq

private def box27136_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram15_run0 0 0 3 7 (95818242043254) false).map Grid.toRows)
private def box27136_10_gram15_left : Option (Grid 12) := box27136_10_gram15_leftRows.map Grid.ofRows
private theorem box27136_10_gram15_left_eq : splitChild? row27136Orientation.signs box27136_10_gram15_run0 0 0 3 7 (95818242043254) false = box27136_10_gram15_left := by decide +kernel

private def box27136_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram15_run0 0 0 3 7 (95818242043254) true).map Grid.toRows)
private def box27136_10_gram15_right : Option (Grid 12) := box27136_10_gram15_rightRows.map Grid.ofRows
private theorem box27136_10_gram15_right_eq : splitChild? row27136Orientation.signs box27136_10_gram15_run0 0 0 3 7 (95818242043254) true = box27136_10_gram15_right := by decide +kernel

private def box27136_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram15_left.bind (run row27136Orientation.signs 11 0x7053704350415431703153a775b3714375bab7a37183))).map Grid.toRows)
private def box27136_10_gram16_run0 : Option (Grid 12) := box27136_10_gram16_run0Rows.map Grid.ofRows
private theorem box27136_10_gram16_run0_eq : (box27136_10_gram15_left.bind (run row27136Orientation.signs 11 0x7053704350415431703153a775b3714375bab7a37183)) = box27136_10_gram16_run0 := by decide +kernel

private theorem box27136_10_gram16_run : box27136_10_gram15_left.bind (run row27136Orientation.signs 11 0x7053704350415431703153a775b3714375bab7a37183) = box27136_10_gram16_run0 :=
  box27136_10_gram16_run0_eq

def box27136_10_gram16 : Tree 12 := .close 11 0x7053704350415431703153a775b3714375bab7a37183
private theorem box27136_10_gram16_checked : box27136_10_gram16.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram16_run (by decide +kernel)

private def box27136_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram15_right.bind (run row27136Orientation.signs 1 0x8273))).map Grid.toRows)
private def box27136_10_gram17_run0 : Option (Grid 12) := box27136_10_gram17_run0Rows.map Grid.ofRows
private theorem box27136_10_gram17_run0_eq : (box27136_10_gram15_right.bind (run row27136Orientation.signs 1 0x8273)) = box27136_10_gram17_run0 := by decide +kernel

private theorem box27136_10_gram17_run : box27136_10_gram15_right.bind (run row27136Orientation.signs 1 0x8273) = box27136_10_gram17_run0 :=
  box27136_10_gram17_run0_eq

private def box27136_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram17_run0 0 0 4 7 (-46695875730765) false).map Grid.toRows)
private def box27136_10_gram17_left : Option (Grid 12) := box27136_10_gram17_leftRows.map Grid.ofRows
private theorem box27136_10_gram17_left_eq : splitChild? row27136Orientation.signs box27136_10_gram17_run0 0 0 4 7 (-46695875730765) false = box27136_10_gram17_left := by decide +kernel

private def box27136_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_10_gram17_run0 0 0 4 7 (-46695875730765) true).map Grid.toRows)
private def box27136_10_gram17_right : Option (Grid 12) := box27136_10_gram17_rightRows.map Grid.ofRows
private theorem box27136_10_gram17_right_eq : splitChild? row27136Orientation.signs box27136_10_gram17_run0 0 0 4 7 (-46695875730765) true = box27136_10_gram17_right := by decide +kernel

private def box27136_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram17_left.bind (run row27136Orientation.signs 32 0xa73070bab7a9b0a9a9b897b8b9a3b7a370a3a073ba53b7a0a870a940a340934090bab0a9b398b0a470a4a9749374a0749074ba53b043a0729781a280a87093bab498b398a974937481438043a07297818271218093baa874a274b9a3847382738073ba538143734142703270b783847371437043847182717341a0417041b398b9a37143429793a471a4a1947194a9749374))).map Grid.toRows)
private def box27136_10_gram18_run0 : Option (Grid 12) := box27136_10_gram18_run0Rows.map Grid.ofRows
private theorem box27136_10_gram18_run0_eq : (box27136_10_gram17_left.bind (run row27136Orientation.signs 32 0xa73070bab7a9b0a9a9b897b8b9a3b7a370a3a073ba53b7a0a870a940a340934090bab0a9b398b0a470a4a9749374a0749074ba53b043a0729781a280a87093bab498b398a974937481438043a07297818271218093baa874a274b9a3847382738073ba538143734142703270b783847371437043847182717341a0417041b398b9a37143429793a471a4a1947194a9749374)) = box27136_10_gram18_run0 := by decide +kernel

private def box27136_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram18_run0.bind (run row27136Orientation.signs 32 0xa73070bab7a9b0a9a9b897b8b9a3b7a370a3a073ba53b7a0a870a940a340934090bab0a9b398b0a470a4a9749374a0749074ba53b043a0729781a280a87093bab498b398a974937481438043a07297818271))).map Grid.toRows)
private def box27136_10_gram18_run32 : Option (Grid 12) := box27136_10_gram18_run32Rows.map Grid.ofRows
private theorem box27136_10_gram18_run32_eq : (box27136_10_gram18_run0.bind (run row27136Orientation.signs 32 0xa73070bab7a9b0a9a9b897b8b9a3b7a370a3a073ba53b7a0a870a940a340934090bab0a9b398b0a470a4a9749374a0749074ba53b043a0729781a280a87093bab498b398a974937481438043a07297818271)) = box27136_10_gram18_run32 := by decide +kernel

private def box27136_10_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram18_run32.bind (run row27136Orientation.signs 9 0xa73070bab7a9b0a9a9b897b8b9a3b7a370a3))).map Grid.toRows)
private def box27136_10_gram18_run64 : Option (Grid 12) := box27136_10_gram18_run64Rows.map Grid.ofRows
private theorem box27136_10_gram18_run64_eq : (box27136_10_gram18_run32.bind (run row27136Orientation.signs 9 0xa73070bab7a9b0a9a9b897b8b9a3b7a370a3)) = box27136_10_gram18_run64 := by decide +kernel

private theorem box27136_10_gram18_run : box27136_10_gram17_left.bind (run row27136Orientation.signs 73 0xa73070bab7a9b0a9a9b897b8b9a3b7a370a3a073ba53b7a0a870a940a340934090bab0a9b398b0a470a4a9749374a0749074ba53b043a0729781a280a87093bab498b398a974937481438043a07297818271218093baa874a274b9a3847382738073ba538143734142703270b783847371437043847182717341a0417041b398b9a37143429793a471a4a1947194a9749374) = box27136_10_gram18_run64 :=
  run_from_eq row27136Orientation.signs 32 41 0xa73070bab7a9b0a9a9b897b8b9a3b7a370a3a073ba53b7a0a870a940a340934090bab0a9b398b0a470a4a9749374a0749074ba53b043a0729781a280a87093bab498b398a974937481438043a07297818271218093baa874a274b9a3847382738073ba538143734142703270b783847371437043847182717341a0417041b398b9a37143429793a471a4a1947194a9749374 box27136_10_gram18_run0_eq (run_from_eq row27136Orientation.signs 32 9 0xa73070bab7a9b0a9a9b897b8b9a3b7a370a3a073ba53b7a0a870a940a340934090bab0a9b398b0a470a4a9749374a0749074ba53b043a0729781a280a87093bab498b398a974937481438043a07297818271 box27136_10_gram18_run32_eq (box27136_10_gram18_run64_eq))

def box27136_10_gram18 : Tree 12 := .close 73 0xa73070bab7a9b0a9a9b897b8b9a3b7a370a3a073ba53b7a0a870a940a340934090bab0a9b398b0a470a4a9749374a0749074ba53b043a0729781a280a87093bab498b398a974937481438043a07297818271218093baa874a274b9a3847382738073ba538143734142703270b783847371437043847182717341a0417041b398b9a37143429793a471a4a1947194a9749374
private theorem box27136_10_gram18_checked : box27136_10_gram18.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box27136_10_gram18_run (by decide +kernel)

private def box27136_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram17_right.bind (run row27136Orientation.signs 32 0x71207096907671b5907475a37642b73242717541423164703270714071302130321097b8b7a8b398b19864976097b296917454b3b9a3b793b473ba538143906276427032928142319321b4a0a870847064704270327071408230713021303210b39864976074b9a3b79380737692a072703292819321a280a87064708230213032108143b043804321303210b49891742174b9a3847342738271a041423121803270a84084303210a094a9749374a17490742173807371437043))).map Grid.toRows)
private def box27136_10_gram19_run0 : Option (Grid 12) := box27136_10_gram19_run0Rows.map Grid.ofRows
private theorem box27136_10_gram19_run0_eq : (box27136_10_gram17_right.bind (run row27136Orientation.signs 32 0x71207096907671b5907475a37642b73242717541423164703270714071302130321097b8b7a8b398b19864976097b296917454b3b9a3b793b473ba538143906276427032928142319321b4a0a870847064704270327071408230713021303210b39864976074b9a3b79380737692a072703292819321a280a87064708230213032108143b043804321303210b49891742174b9a3847342738271a041423121803270a84084303210a094a9749374a17490742173807371437043)) = box27136_10_gram19_run0 := by decide +kernel

private def box27136_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram19_run0.bind (run row27136Orientation.signs 32 0x71207096907671b5907475a37642b73242717541423164703270714071302130321097b8b7a8b398b19864976097b296917454b3b9a3b793b473ba538143906276427032928142319321b4a0a870847064704270327071408230713021303210b39864976074b9a3b79380737692a072703292819321a280a870))).map Grid.toRows)
private def box27136_10_gram19_run32 : Option (Grid 12) := box27136_10_gram19_run32Rows.map Grid.ofRows
private theorem box27136_10_gram19_run32_eq : (box27136_10_gram19_run0.bind (run row27136Orientation.signs 32 0x71207096907671b5907475a37642b73242717541423164703270714071302130321097b8b7a8b398b19864976097b296917454b3b9a3b793b473ba538143906276427032928142319321b4a0a870847064704270327071408230713021303210b39864976074b9a3b79380737692a072703292819321a280a870)) = box27136_10_gram19_run32 := by decide +kernel

private def box27136_10_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_10_gram19_run32.bind (run row27136Orientation.signs 29 0x71207096907671b5907475a37642b73242717541423164703270714071302130321097b8b7a8b398b19864976097b296917454b3b9a3b793b473))).map Grid.toRows)
private def box27136_10_gram19_run64 : Option (Grid 12) := box27136_10_gram19_run64Rows.map Grid.ofRows
private theorem box27136_10_gram19_run64_eq : (box27136_10_gram19_run32.bind (run row27136Orientation.signs 29 0x71207096907671b5907475a37642b73242717541423164703270714071302130321097b8b7a8b398b19864976097b296917454b3b9a3b793b473)) = box27136_10_gram19_run64 := by decide +kernel

private theorem box27136_10_gram19_run : box27136_10_gram17_right.bind (run row27136Orientation.signs 93 0x71207096907671b5907475a37642b73242717541423164703270714071302130321097b8b7a8b398b19864976097b296917454b3b9a3b793b473ba538143906276427032928142319321b4a0a870847064704270327071408230713021303210b39864976074b9a3b79380737692a072703292819321a280a87064708230213032108143b043804321303210b49891742174b9a3847342738271a041423121803270a84084303210a094a9749374a17490742173807371437043) = box27136_10_gram19_run64 :=
  run_from_eq row27136Orientation.signs 32 61 0x71207096907671b5907475a37642b73242717541423164703270714071302130321097b8b7a8b398b19864976097b296917454b3b9a3b793b473ba538143906276427032928142319321b4a0a870847064704270327071408230713021303210b39864976074b9a3b79380737692a072703292819321a280a87064708230213032108143b043804321303210b49891742174b9a3847342738271a041423121803270a84084303210a094a9749374a17490742173807371437043 box27136_10_gram19_run0_eq (run_from_eq row27136Orientation.signs 32 29 0x71207096907671b5907475a37642b73242717541423164703270714071302130321097b8b7a8b398b19864976097b296917454b3b9a3b793b473ba538143906276427032928142319321b4a0a870847064704270327071408230713021303210b39864976074b9a3b79380737692a072703292819321a280a870 box27136_10_gram19_run32_eq (box27136_10_gram19_run64_eq))

def box27136_10_gram19 : Tree 12 := .close 93 0x71207096907671b5907475a37642b73242717541423164703270714071302130321097b8b7a8b398b19864976097b296917454b3b9a3b793b473ba538143906276427032928142319321b4a0a870847064704270327071408230713021303210b39864976074b9a3b79380737692a072703292819321a280a87064708230213032108143b043804321303210b49891742174b9a3847342738271a041423121803270a84084303210a094a9749374a17490742173807371437043
private theorem box27136_10_gram19_checked : box27136_10_gram19.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box27136_10_gram19_run (by decide +kernel)

def box27136_10_gram17 : Tree 12 := .split 1 0x8273 4 7 (-46695875730765) box27136_10_gram18 box27136_10_gram19
private theorem box27136_10_gram17_checked : box27136_10_gram17.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram17_run box27136_10_gram17_left_eq box27136_10_gram17_right_eq box27136_10_gram18_checked box27136_10_gram19_checked

def box27136_10_gram15 : Tree 12 := .split 4 0xb051b198b9a3a974 3 7 (95818242043254) box27136_10_gram16 box27136_10_gram17
private theorem box27136_10_gram15_checked : box27136_10_gram15.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram15_run box27136_10_gram15_left_eq box27136_10_gram15_right_eq box27136_10_gram16_checked box27136_10_gram17_checked

def box27136_10_gram5 : Tree 12 := .split 0 0x0 4 7 (-68986032597279) box27136_10_gram6 box27136_10_gram15
private theorem box27136_10_gram5_checked : box27136_10_gram5.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram5_run box27136_10_gram5_left_eq box27136_10_gram5_right_eq box27136_10_gram6_checked box27136_10_gram15_checked

def box27136_10_gram3 : Tree 12 := .split 0 0x0 3 7 (73411554828950) box27136_10_gram4 box27136_10_gram5
private theorem box27136_10_gram3_checked : box27136_10_gram3.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27136_10_gram3_run box27136_10_gram3_left_eq box27136_10_gram3_right_eq box27136_10_gram4_checked box27136_10_gram5_checked

def box27136_10_gram1 : Tree 12 := .split 0 0x0 4 7 (-113566346330308) box27136_10_gram2 box27136_10_gram3
theorem box27136_10_gram1_checked : box27136_10_gram1.checkToFrom row27136Orientation.signs (fun _ => false) box27136_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27136_10_gram1_run box27136_10_gram1_left_eq box27136_10_gram1_right_eq box27136_10_gram2_checked box27136_10_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
