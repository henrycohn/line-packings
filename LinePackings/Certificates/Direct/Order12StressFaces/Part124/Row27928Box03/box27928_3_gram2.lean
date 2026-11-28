module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box03.Bounds

/-! # Gram checks for row 27928 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_3_gram2_run : box27928_3_gram1_left.bind (run row27928Orientation.signs 0 0x0) = box27928_3_gram1_left :=
  run_from_zero row27928Orientation.signs 0 box27928_3_gram1_left

private def box27928_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram1_left 0 0 1 9 (67434296973385) false).map Grid.toRows)
private def box27928_3_gram2_left : Option (Grid 12) := box27928_3_gram2_leftRows.map Grid.ofRows
private theorem box27928_3_gram2_left_eq : splitChild? row27928Orientation.signs box27928_3_gram1_left 0 0 1 9 (67434296973385) false = box27928_3_gram2_left := by decide +kernel

private def box27928_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram1_left 0 0 1 9 (67434296973385) true).map Grid.toRows)
private def box27928_3_gram2_right : Option (Grid 12) := box27928_3_gram2_rightRows.map Grid.ofRows
private theorem box27928_3_gram2_right_eq : splitChild? row27928Orientation.signs box27928_3_gram1_left 0 0 1 9 (67434296973385) true = box27928_3_gram2_right := by decide +kernel

private theorem box27928_3_gram3_run : box27928_3_gram2_left.bind (run row27928Orientation.signs 0 0x0) = box27928_3_gram2_left :=
  run_from_zero row27928Orientation.signs 0 box27928_3_gram2_left

private def box27928_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram2_left 0 0 1 6 (52073465949965) false).map Grid.toRows)
private def box27928_3_gram3_left : Option (Grid 12) := box27928_3_gram3_leftRows.map Grid.ofRows
private theorem box27928_3_gram3_left_eq : splitChild? row27928Orientation.signs box27928_3_gram2_left 0 0 1 6 (52073465949965) false = box27928_3_gram3_left := by decide +kernel

private def box27928_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram2_left 0 0 1 6 (52073465949965) true).map Grid.toRows)
private def box27928_3_gram3_right : Option (Grid 12) := box27928_3_gram3_rightRows.map Grid.ofRows
private theorem box27928_3_gram3_right_eq : splitChild? row27928Orientation.signs box27928_3_gram2_left 0 0 1 6 (52073465949965) true = box27928_3_gram3_right := by decide +kernel

private def box27928_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram3_left.bind (run row27928Orientation.signs 32 0x942042b7b283908394a0b49042903210b398a08680b3b98382613261b0516031602194a0219063b8b398b986b186b983b083b65394a18691a091809192615061a031603163b8b398b986a186b9838163b6538691219063b8b398b98381638691b398b986a38681638691))).map Grid.toRows)
private def box27928_3_gram4_run0 : Option (Grid 12) := box27928_3_gram4_run0Rows.map Grid.ofRows
private theorem box27928_3_gram4_run0_eq : (box27928_3_gram3_left.bind (run row27928Orientation.signs 32 0x942042b7b283908394a0b49042903210b398a08680b3b98382613261b0516031602194a0219063b8b398b986b186b983b083b65394a18691a091809192615061a031603163b8b398b986a186b9838163b6538691219063b8b398b98381638691b398b986a38681638691)) = box27928_3_gram4_run0 := by decide +kernel

private def box27928_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram4_run0.bind (run row27928Orientation.signs 21 0x942042b7b283908394a0b49042903210b398a08680b3b98382613261b0516031602194a0219063b8b398))).map Grid.toRows)
private def box27928_3_gram4_run32 : Option (Grid 12) := box27928_3_gram4_run32Rows.map Grid.ofRows
private theorem box27928_3_gram4_run32_eq : (box27928_3_gram4_run0.bind (run row27928Orientation.signs 21 0x942042b7b283908394a0b49042903210b398a08680b3b98382613261b0516031602194a0219063b8b398)) = box27928_3_gram4_run32 := by decide +kernel

private theorem box27928_3_gram4_run : box27928_3_gram3_left.bind (run row27928Orientation.signs 53 0x942042b7b283908394a0b49042903210b398a08680b3b98382613261b0516031602194a0219063b8b398b986b186b983b083b65394a18691a091809192615061a031603163b8b398b986a186b9838163b6538691219063b8b398b98381638691b398b986a38681638691) = box27928_3_gram4_run32 :=
  run_from_eq row27928Orientation.signs 32 21 0x942042b7b283908394a0b49042903210b398a08680b3b98382613261b0516031602194a0219063b8b398b986b186b983b083b65394a18691a091809192615061a031603163b8b398b986a186b9838163b6538691219063b8b398b98381638691b398b986a38681638691 box27928_3_gram4_run0_eq (box27928_3_gram4_run32_eq)

def box27928_3_gram4 : Tree 12 := .close 53 0x942042b7b283908394a0b49042903210b398a08680b3b98382613261b0516031602194a0219063b8b398b986b186b983b083b65394a18691a091809192615061a031603163b8b398b986a186b9838163b6538691219063b8b398b98381638691b398b986a38681638691
private theorem box27928_3_gram4_checked : box27928_3_gram4.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box27928_3_gram4_run (by decide +kernel)

private theorem box27928_3_gram5_run : box27928_3_gram3_right.bind (run row27928Orientation.signs 0 0x0) = box27928_3_gram3_right :=
  run_from_zero row27928Orientation.signs 0 box27928_3_gram3_right

private def box27928_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram3_right 0 0 1 9 (44462408674575) false).map Grid.toRows)
private def box27928_3_gram5_left : Option (Grid 12) := box27928_3_gram5_leftRows.map Grid.ofRows
private theorem box27928_3_gram5_left_eq : splitChild? row27928Orientation.signs box27928_3_gram3_right 0 0 1 9 (44462408674575) false = box27928_3_gram5_left := by decide +kernel

private def box27928_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram3_right 0 0 1 9 (44462408674575) true).map Grid.toRows)
private def box27928_3_gram5_right : Option (Grid 12) := box27928_3_gram5_rightRows.map Grid.ofRows
private theorem box27928_3_gram5_right_eq : splitChild? row27928Orientation.signs box27928_3_gram3_right 0 0 1 9 (44462408674575) true = box27928_3_gram5_right := by decide +kernel

private def box27928_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram5_left.bind (run row27928Orientation.signs 32 0xb398b198b05194a042b7b986b186b983b283b6538291a091b49021903210b398b986b9839083b6538091b05194a02190b398b986b186b983b0839083b653a0918091b398b986b9839083b653b398b986b9836083b65380915061603163a963b8b398b986b9839083b65394a18691a3918091a031b398a196b986b685819385638691))).map Grid.toRows)
private def box27928_3_gram6_run0 : Option (Grid 12) := box27928_3_gram6_run0Rows.map Grid.ofRows
private theorem box27928_3_gram6_run0_eq : (box27928_3_gram5_left.bind (run row27928Orientation.signs 32 0xb398b198b05194a042b7b986b186b983b283b6538291a091b49021903210b398b986b9839083b6538091b05194a02190b398b986b186b983b0839083b653a0918091b398b986b9839083b653b398b986b9836083b65380915061603163a963b8b398b986b9839083b65394a18691a3918091a031b398a196b986b685819385638691)) = box27928_3_gram6_run0 := by decide +kernel

private def box27928_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram6_run0.bind (run row27928Orientation.signs 32 0xb398b198b05194a042b7b986b186b983b283b6538291a091b49021903210b398b986b9839083b6538091b05194a02190b398b986b186b983b0839083b653a0918091))).map Grid.toRows)
private def box27928_3_gram6_run32 : Option (Grid 12) := box27928_3_gram6_run32Rows.map Grid.ofRows
private theorem box27928_3_gram6_run32_eq : (box27928_3_gram6_run0.bind (run row27928Orientation.signs 32 0xb398b198b05194a042b7b986b186b983b283b6538291a091b49021903210b398b986b9839083b6538091b05194a02190b398b986b186b983b0839083b653a0918091)) = box27928_3_gram6_run32 := by decide +kernel

private def box27928_3_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram6_run32.bind (run row27928Orientation.signs 1 0xb398))).map Grid.toRows)
private def box27928_3_gram6_run64 : Option (Grid 12) := box27928_3_gram6_run64Rows.map Grid.ofRows
private theorem box27928_3_gram6_run64_eq : (box27928_3_gram6_run32.bind (run row27928Orientation.signs 1 0xb398)) = box27928_3_gram6_run64 := by decide +kernel

private theorem box27928_3_gram6_run : box27928_3_gram5_left.bind (run row27928Orientation.signs 65 0xb398b198b05194a042b7b986b186b983b283b6538291a091b49021903210b398b986b9839083b6538091b05194a02190b398b986b186b983b0839083b653a0918091b398b986b9839083b653b398b986b9836083b65380915061603163a963b8b398b986b9839083b65394a18691a3918091a031b398a196b986b685819385638691) = box27928_3_gram6_run64 :=
  run_from_eq row27928Orientation.signs 32 33 0xb398b198b05194a042b7b986b186b983b283b6538291a091b49021903210b398b986b9839083b6538091b05194a02190b398b986b186b983b0839083b653a0918091b398b986b9839083b653b398b986b9836083b65380915061603163a963b8b398b986b9839083b65394a18691a3918091a031b398a196b986b685819385638691 box27928_3_gram6_run0_eq (run_from_eq row27928Orientation.signs 32 1 0xb398b198b05194a042b7b986b186b983b283b6538291a091b49021903210b398b986b9839083b6538091b05194a02190b398b986b186b983b0839083b653a0918091 box27928_3_gram6_run32_eq (box27928_3_gram6_run64_eq))

private def box27928_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram6_run64 0 0 1 6 (69696066346627) false).map Grid.toRows)
private def box27928_3_gram6_left : Option (Grid 12) := box27928_3_gram6_leftRows.map Grid.ofRows
private theorem box27928_3_gram6_left_eq : splitChild? row27928Orientation.signs box27928_3_gram6_run64 0 0 1 6 (69696066346627) false = box27928_3_gram6_left := by decide +kernel

private def box27928_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram6_run64 0 0 1 6 (69696066346627) true).map Grid.toRows)
private def box27928_3_gram6_right : Option (Grid 12) := box27928_3_gram6_rightRows.map Grid.ofRows
private theorem box27928_3_gram6_right_eq : splitChild? row27928Orientation.signs box27928_3_gram6_run64 0 0 1 6 (69696066346627) true = box27928_3_gram6_right := by decide +kernel

private def box27928_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram6_left.bind (run row27928Orientation.signs 10 0x914294a14291219042b7a196b28382919261b490))).map Grid.toRows)
private def box27928_3_gram7_run0 : Option (Grid 12) := box27928_3_gram7_run0Rows.map Grid.ofRows
private theorem box27928_3_gram7_run0_eq : (box27928_3_gram6_left.bind (run row27928Orientation.signs 10 0x914294a14291219042b7a196b28382919261b490)) = box27928_3_gram7_run0 := by decide +kernel

private theorem box27928_3_gram7_run : box27928_3_gram6_left.bind (run row27928Orientation.signs 10 0x914294a14291219042b7a196b28382919261b490) = box27928_3_gram7_run0 :=
  box27928_3_gram7_run0_eq

def box27928_3_gram7 : Tree 12 := .close 10 0x914294a14291219042b7a196b28382919261b490
private theorem box27928_3_gram7_checked : box27928_3_gram7.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box27928_3_gram7_run (by decide +kernel)

private def box27928_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram6_right.bind (run row27928Orientation.signs 32 0xb294b274b983b4724291b490b39842b7b986b274b983b653b253b47294a15361b051b49063b8b39842b7a196b986b186b274b983b083b653b253869142915261b06150616031b490))).map Grid.toRows)
private def box27928_3_gram8_run0 : Option (Grid 12) := box27928_3_gram8_run0Rows.map Grid.ofRows
private theorem box27928_3_gram8_run0_eq : (box27928_3_gram6_right.bind (run row27928Orientation.signs 32 0xb294b274b983b4724291b490b39842b7b986b274b983b653b253b47294a15361b051b49063b8b39842b7a196b986b186b274b983b083b653b253869142915261b06150616031b490)) = box27928_3_gram8_run0 := by decide +kernel

private def box27928_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram8_run0.bind (run row27928Orientation.signs 4 0xb294b274b983b472))).map Grid.toRows)
private def box27928_3_gram8_run32 : Option (Grid 12) := box27928_3_gram8_run32Rows.map Grid.ofRows
private theorem box27928_3_gram8_run32_eq : (box27928_3_gram8_run0.bind (run row27928Orientation.signs 4 0xb294b274b983b472)) = box27928_3_gram8_run32 := by decide +kernel

private theorem box27928_3_gram8_run : box27928_3_gram6_right.bind (run row27928Orientation.signs 36 0xb294b274b983b4724291b490b39842b7b986b274b983b653b253b47294a15361b051b49063b8b39842b7a196b986b186b274b983b083b653b253869142915261b06150616031b490) = box27928_3_gram8_run32 :=
  run_from_eq row27928Orientation.signs 32 4 0xb294b274b983b4724291b490b39842b7b986b274b983b653b253b47294a15361b051b49063b8b39842b7a196b986b186b274b983b083b653b253869142915261b06150616031b490 box27928_3_gram8_run0_eq (box27928_3_gram8_run32_eq)

def box27928_3_gram8 : Tree 12 := .close 36 0xb294b274b983b4724291b490b39842b7b986b274b983b653b253b47294a15361b051b49063b8b39842b7a196b986b186b274b983b083b653b253869142915261b06150616031b490
private theorem box27928_3_gram8_checked : box27928_3_gram8.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box27928_3_gram8_run (by decide +kernel)

def box27928_3_gram6 : Tree 12 := .split 65 0xb398b198b05194a042b7b986b186b983b283b6538291a091b49021903210b398b986b9839083b6538091b05194a02190b398b986b186b983b0839083b653a0918091b398b986b9839083b653b398b986b9836083b65380915061603163a963b8b398b986b9839083b65394a18691a3918091a031b398a196b986b685819385638691 1 6 (69696066346627) box27928_3_gram7 box27928_3_gram8
private theorem box27928_3_gram6_checked : box27928_3_gram6.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box27928_3_gram6_run box27928_3_gram6_left_eq box27928_3_gram6_right_eq box27928_3_gram7_checked box27928_3_gram8_checked

private def box27928_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram5_right.bind (run row27928Orientation.signs 25 0x409194a09083a062a0918091409194a0a296b08390836083a06294a18691a291a0918091926152612190a196819360919031))).map Grid.toRows)
private def box27928_3_gram9_run0 : Option (Grid 12) := box27928_3_gram9_run0Rows.map Grid.ofRows
private theorem box27928_3_gram9_run0_eq : (box27928_3_gram5_right.bind (run row27928Orientation.signs 25 0x409194a09083a062a0918091409194a0a296b08390836083a06294a18691a291a0918091926152612190a196819360919031)) = box27928_3_gram9_run0 := by decide +kernel

private theorem box27928_3_gram9_run : box27928_3_gram5_right.bind (run row27928Orientation.signs 25 0x409194a09083a062a0918091409194a0a296b08390836083a06294a18691a291a0918091926152612190a196819360919031) = box27928_3_gram9_run0 :=
  box27928_3_gram9_run0_eq

private def box27928_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram9_run0 0 0 1 6 (69696066346627) false).map Grid.toRows)
private def box27928_3_gram9_left : Option (Grid 12) := box27928_3_gram9_leftRows.map Grid.ofRows
private theorem box27928_3_gram9_left_eq : splitChild? row27928Orientation.signs box27928_3_gram9_run0 0 0 1 6 (69696066346627) false = box27928_3_gram9_left := by decide +kernel

private def box27928_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram9_run0 0 0 1 6 (69696066346627) true).map Grid.toRows)
private def box27928_3_gram9_right : Option (Grid 12) := box27928_3_gram9_rightRows.map Grid.ofRows
private theorem box27928_3_gram9_right_eq : splitChild? row27928Orientation.signs box27928_3_gram9_run0 0 0 1 6 (69696066346627) true = box27928_3_gram9_right := by decide +kernel

private def box27928_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram9_left.bind (run row27928Orientation.signs 32 0x942042b7b28382913291409194a0b49021903210b398b986b695b983a0914091b05194a0b398a196b986b186b6859083a062869180914091956185619261506160319521602194a02190))).map Grid.toRows)
private def box27928_3_gram10_run0 : Option (Grid 12) := box27928_3_gram10_run0Rows.map Grid.ofRows
private theorem box27928_3_gram10_run0_eq : (box27928_3_gram9_left.bind (run row27928Orientation.signs 32 0x942042b7b28382913291409194a0b49021903210b398b986b695b983a0914091b05194a0b398a196b986b186b6859083a062869180914091956185619261506160319521602194a02190)) = box27928_3_gram10_run0 := by decide +kernel

private def box27928_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram10_run0.bind (run row27928Orientation.signs 5 0x942042b7b28382913291))).map Grid.toRows)
private def box27928_3_gram10_run32 : Option (Grid 12) := box27928_3_gram10_run32Rows.map Grid.ofRows
private theorem box27928_3_gram10_run32_eq : (box27928_3_gram10_run0.bind (run row27928Orientation.signs 5 0x942042b7b28382913291)) = box27928_3_gram10_run32 := by decide +kernel

private theorem box27928_3_gram10_run : box27928_3_gram9_left.bind (run row27928Orientation.signs 37 0x942042b7b28382913291409194a0b49021903210b398b986b695b983a0914091b05194a0b398a196b986b186b6859083a062869180914091956185619261506160319521602194a02190) = box27928_3_gram10_run32 :=
  run_from_eq row27928Orientation.signs 32 5 0x942042b7b28382913291409194a0b49021903210b398b986b695b983a0914091b05194a0b398a196b986b186b6859083a062869180914091956185619261506160319521602194a02190 box27928_3_gram10_run0_eq (box27928_3_gram10_run32_eq)

def box27928_3_gram10 : Tree 12 := .close 37 0x942042b7b28382913291409194a0b49021903210b398b986b695b983a0914091b05194a0b398a196b986b186b6859083a062869180914091956185619261506160319521602194a02190
private theorem box27928_3_gram10_checked : box27928_3_gram10.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box27928_3_gram10_run (by decide +kernel)

private def box27928_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram9_right.bind (run row27928Orientation.signs 27 0x42b7b28342913291b490b983b05194a03210b386b186b685a06240918561852194a02190a296a0628691639182919261526150616031))).map Grid.toRows)
private def box27928_3_gram11_run0 : Option (Grid 12) := box27928_3_gram11_run0Rows.map Grid.ofRows
private theorem box27928_3_gram11_run0_eq : (box27928_3_gram9_right.bind (run row27928Orientation.signs 27 0x42b7b28342913291b490b983b05194a03210b386b186b685a06240918561852194a02190a296a0628691639182919261526150616031)) = box27928_3_gram11_run0 := by decide +kernel

private theorem box27928_3_gram11_run : box27928_3_gram9_right.bind (run row27928Orientation.signs 27 0x42b7b28342913291b490b983b05194a03210b386b186b685a06240918561852194a02190a296a0628691639182919261526150616031) = box27928_3_gram11_run0 :=
  box27928_3_gram11_run0_eq

def box27928_3_gram11 : Tree 12 := .close 27 0x42b7b28342913291b490b983b05194a03210b386b186b685a06240918561852194a02190a296a0628691639182919261526150616031
private theorem box27928_3_gram11_checked : box27928_3_gram11.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box27928_3_gram11_run (by decide +kernel)

def box27928_3_gram9 : Tree 12 := .split 25 0x409194a09083a062a0918091409194a0a296b08390836083a06294a18691a291a0918091926152612190a196819360919031 1 6 (69696066346627) box27928_3_gram10 box27928_3_gram11
private theorem box27928_3_gram9_checked : box27928_3_gram9.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box27928_3_gram9_run box27928_3_gram9_left_eq box27928_3_gram9_right_eq box27928_3_gram10_checked box27928_3_gram11_checked

def box27928_3_gram5 : Tree 12 := .split 0 0x0 1 9 (44462408674575) box27928_3_gram6 box27928_3_gram9
private theorem box27928_3_gram5_checked : box27928_3_gram5.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box27928_3_gram5_run box27928_3_gram5_left_eq box27928_3_gram5_right_eq box27928_3_gram6_checked box27928_3_gram9_checked

def box27928_3_gram3 : Tree 12 := .split 0 0x0 1 6 (52073465949965) box27928_3_gram4 box27928_3_gram5
private theorem box27928_3_gram3_checked : box27928_3_gram3.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box27928_3_gram3_run box27928_3_gram3_left_eq box27928_3_gram3_right_eq box27928_3_gram4_checked box27928_3_gram5_checked

private def box27928_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram2_right.bind (run row27928Orientation.signs 1 0x9031))).map Grid.toRows)
private def box27928_3_gram12_run0 : Option (Grid 12) := box27928_3_gram12_run0Rows.map Grid.ofRows
private theorem box27928_3_gram12_run0_eq : (box27928_3_gram2_right.bind (run row27928Orientation.signs 1 0x9031)) = box27928_3_gram12_run0 := by decide +kernel

private theorem box27928_3_gram12_run : box27928_3_gram2_right.bind (run row27928Orientation.signs 1 0x9031) = box27928_3_gram12_run0 :=
  box27928_3_gram12_run0_eq

private def box27928_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram12_run0 0 0 1 6 (52073465949965) false).map Grid.toRows)
private def box27928_3_gram12_left : Option (Grid 12) := box27928_3_gram12_leftRows.map Grid.ofRows
private theorem box27928_3_gram12_left_eq : splitChild? row27928Orientation.signs box27928_3_gram12_run0 0 0 1 6 (52073465949965) false = box27928_3_gram12_left := by decide +kernel

private def box27928_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram12_run0 0 0 1 6 (52073465949965) true).map Grid.toRows)
private def box27928_3_gram12_right : Option (Grid 12) := box27928_3_gram12_rightRows.map Grid.ofRows
private theorem box27928_3_gram12_right_eq : splitChild? row27928Orientation.signs box27928_3_gram12_run0 0 0 1 6 (52073465949965) true = box27928_3_gram12_right := by decide +kernel

private def box27928_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram12_left.bind (run row27928Orientation.signs 1 0x6031))).map Grid.toRows)
private def box27928_3_gram13_run0 : Option (Grid 12) := box27928_3_gram13_run0Rows.map Grid.ofRows
private theorem box27928_3_gram13_run0_eq : (box27928_3_gram12_left.bind (run row27928Orientation.signs 1 0x6031)) = box27928_3_gram13_run0 := by decide +kernel

private theorem box27928_3_gram13_run : box27928_3_gram12_left.bind (run row27928Orientation.signs 1 0x6031) = box27928_3_gram13_run0 :=
  box27928_3_gram13_run0_eq

private def box27928_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram13_run0 0 0 1 9 (90406185272195) false).map Grid.toRows)
private def box27928_3_gram13_left : Option (Grid 12) := box27928_3_gram13_leftRows.map Grid.ofRows
private theorem box27928_3_gram13_left_eq : splitChild? row27928Orientation.signs box27928_3_gram13_run0 0 0 1 9 (90406185272195) false = box27928_3_gram13_left := by decide +kernel

private def box27928_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram13_run0 0 0 1 9 (90406185272195) true).map Grid.toRows)
private def box27928_3_gram13_right : Option (Grid 12) := box27928_3_gram13_rightRows.map Grid.ofRows
private theorem box27928_3_gram13_right_eq : splitChild? row27928Orientation.signs box27928_3_gram13_run0 0 0 1 9 (90406185272195) true = box27928_3_gram13_right := by decide +kernel

private def box27928_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram13_left.bind (run row27928Orientation.signs 23 0x94a0409194a08493b65343914091532194a086913291a091a08152612190a196a096a1868193b083869180919031))).map Grid.toRows)
private def box27928_3_gram14_run0 : Option (Grid 12) := box27928_3_gram14_run0Rows.map Grid.ofRows
private theorem box27928_3_gram14_run0_eq : (box27928_3_gram13_left.bind (run row27928Orientation.signs 23 0x94a0409194a08493b65343914091532194a086913291a091a08152612190a196a096a1868193b083869180919031)) = box27928_3_gram14_run0 := by decide +kernel

private theorem box27928_3_gram14_run : box27928_3_gram13_left.bind (run row27928Orientation.signs 23 0x94a0409194a08493b65343914091532194a086913291a091a08152612190a196a096a1868193b083869180919031) = box27928_3_gram14_run0 :=
  box27928_3_gram14_run0_eq

private def box27928_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram14_run0 0 0 1 6 (34450865553303) false).map Grid.toRows)
private def box27928_3_gram14_left : Option (Grid 12) := box27928_3_gram14_leftRows.map Grid.ofRows
private theorem box27928_3_gram14_left_eq : splitChild? row27928Orientation.signs box27928_3_gram14_run0 0 0 1 6 (34450865553303) false = box27928_3_gram14_left := by decide +kernel

private def box27928_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram14_run0 0 0 1 6 (34450865553303) true).map Grid.toRows)
private def box27928_3_gram14_right : Option (Grid 12) := box27928_3_gram14_rightRows.map Grid.ofRows
private theorem box27928_3_gram14_right_eq : splitChild? row27928Orientation.signs box27928_3_gram14_run0 0 0 1 6 (34450865553303) true = box27928_3_gram14_right := by decide +kernel

private def box27928_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram14_left.bind (run row27928Orientation.signs 8 0x635163b8b398b98686936193b6536351))).map Grid.toRows)
private def box27928_3_gram15_run0 : Option (Grid 12) := box27928_3_gram15_run0Rows.map Grid.ofRows
private theorem box27928_3_gram15_run0_eq : (box27928_3_gram14_left.bind (run row27928Orientation.signs 8 0x635163b8b398b98686936193b6536351)) = box27928_3_gram15_run0 := by decide +kernel

private theorem box27928_3_gram15_run : box27928_3_gram14_left.bind (run row27928Orientation.signs 8 0x635163b8b398b98686936193b6536351) = box27928_3_gram15_run0 :=
  box27928_3_gram15_run0_eq

def box27928_3_gram15 : Tree 12 := .close 8 0x635163b8b398b98686936193b6536351
private theorem box27928_3_gram15_checked : box27928_3_gram15.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box27928_3_gram15_run (by decide +kernel)

private def box27928_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram14_right.bind (run row27928Orientation.signs 32 0x428787648472764284916491826194a04290219042b7b283a0628261602194a0b4903210a296b386b685b983a062a2913291a091b38185619261b0512190a196b186b6858691639185619261506160316021))).map Grid.toRows)
private def box27928_3_gram16_run0 : Option (Grid 12) := box27928_3_gram16_run0Rows.map Grid.ofRows
private theorem box27928_3_gram16_run0_eq : (box27928_3_gram14_right.bind (run row27928Orientation.signs 32 0x428787648472764284916491826194a04290219042b7b283a0628261602194a0b4903210a296b386b685b983a062a2913291a091b38185619261b0512190a196b186b6858691639185619261506160316021)) = box27928_3_gram16_run0 := by decide +kernel

private def box27928_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram16_run0.bind (run row27928Orientation.signs 9 0x428787648472764284916491826194a04290))).map Grid.toRows)
private def box27928_3_gram16_run32 : Option (Grid 12) := box27928_3_gram16_run32Rows.map Grid.ofRows
private theorem box27928_3_gram16_run32_eq : (box27928_3_gram16_run0.bind (run row27928Orientation.signs 9 0x428787648472764284916491826194a04290)) = box27928_3_gram16_run32 := by decide +kernel

private theorem box27928_3_gram16_run : box27928_3_gram14_right.bind (run row27928Orientation.signs 41 0x428787648472764284916491826194a04290219042b7b283a0628261602194a0b4903210a296b386b685b983a062a2913291a091b38185619261b0512190a196b186b6858691639185619261506160316021) = box27928_3_gram16_run32 :=
  run_from_eq row27928Orientation.signs 32 9 0x428787648472764284916491826194a04290219042b7b283a0628261602194a0b4903210a296b386b685b983a062a2913291a091b38185619261b0512190a196b186b6858691639185619261506160316021 box27928_3_gram16_run0_eq (box27928_3_gram16_run32_eq)

def box27928_3_gram16 : Tree 12 := .close 41 0x428787648472764284916491826194a04290219042b7b283a0628261602194a0b4903210a296b386b685b983a062a2913291a091b38185619261b0512190a196b186b6858691639185619261506160316021
private theorem box27928_3_gram16_checked : box27928_3_gram16.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box27928_3_gram16_run (by decide +kernel)

def box27928_3_gram14 : Tree 12 := .split 23 0x94a0409194a08493b65343914091532194a086913291a091a08152612190a196a096a1868193b083869180919031 1 6 (34450865553303) box27928_3_gram15 box27928_3_gram16
private theorem box27928_3_gram14_checked : box27928_3_gram14.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box27928_3_gram14_run box27928_3_gram14_left_eq box27928_3_gram14_right_eq box27928_3_gram15_checked box27928_3_gram16_checked

private def box27928_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram13_right.bind (run row27928Orientation.signs 32 0x8074804370928472849143918291429140919781827187619741923190319721762194a02130321071a4819376a27182a762a162a062913286919231903121303210a29684938193913243918291329140919231602194a0213032103291a091a08121303210a1968193a062a29132918091903160212190))).map Grid.toRows)
private def box27928_3_gram17_run0 : Option (Grid 12) := box27928_3_gram17_run0Rows.map Grid.ofRows
private theorem box27928_3_gram17_run0_eq : (box27928_3_gram13_right.bind (run row27928Orientation.signs 32 0x8074804370928472849143918291429140919781827187619741923190319721762194a02130321071a4819376a27182a762a162a062913286919231903121303210a29684938193913243918291329140919231602194a0213032103291a091a08121303210a1968193a062a29132918091903160212190)) = box27928_3_gram17_run0 := by decide +kernel

private def box27928_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram17_run0.bind (run row27928Orientation.signs 28 0x8074804370928472849143918291429140919781827187619741923190319721762194a02130321071a4819376a27182a762a162a0629132))).map Grid.toRows)
private def box27928_3_gram17_run32 : Option (Grid 12) := box27928_3_gram17_run32Rows.map Grid.ofRows
private theorem box27928_3_gram17_run32_eq : (box27928_3_gram17_run0.bind (run row27928Orientation.signs 28 0x8074804370928472849143918291429140919781827187619741923190319721762194a02130321071a4819376a27182a762a162a0629132)) = box27928_3_gram17_run32 := by decide +kernel

private theorem box27928_3_gram17_run : box27928_3_gram13_right.bind (run row27928Orientation.signs 60 0x8074804370928472849143918291429140919781827187619741923190319721762194a02130321071a4819376a27182a762a162a062913286919231903121303210a29684938193913243918291329140919231602194a0213032103291a091a08121303210a1968193a062a29132918091903160212190) = box27928_3_gram17_run32 :=
  run_from_eq row27928Orientation.signs 32 28 0x8074804370928472849143918291429140919781827187619741923190319721762194a02130321071a4819376a27182a762a162a062913286919231903121303210a29684938193913243918291329140919231602194a0213032103291a091a08121303210a1968193a062a29132918091903160212190 box27928_3_gram17_run0_eq (box27928_3_gram17_run32_eq)

def box27928_3_gram17 : Tree 12 := .close 60 0x8074804370928472849143918291429140919781827187619741923190319721762194a02130321071a4819376a27182a762a162a062913286919231903121303210a29684938193913243918291329140919231602194a0213032103291a091a08121303210a1968193a062a29132918091903160212190
private theorem box27928_3_gram17_checked : box27928_3_gram17.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box27928_3_gram17_run (by decide +kernel)

def box27928_3_gram13 : Tree 12 := .split 1 0x6031 1 9 (90406185272195) box27928_3_gram14 box27928_3_gram17
private theorem box27928_3_gram13_checked : box27928_3_gram13.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box27928_3_gram13_run box27928_3_gram13_left_eq box27928_3_gram13_right_eq box27928_3_gram14_checked box27928_3_gram17_checked

private def box27928_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram12_right.bind (run row27928Orientation.signs 1 0x6031))).map Grid.toRows)
private def box27928_3_gram18_run0 : Option (Grid 12) := box27928_3_gram18_run0Rows.map Grid.ofRows
private theorem box27928_3_gram18_run0_eq : (box27928_3_gram12_right.bind (run row27928Orientation.signs 1 0x6031)) = box27928_3_gram18_run0 := by decide +kernel

private theorem box27928_3_gram18_run : box27928_3_gram12_right.bind (run row27928Orientation.signs 1 0x6031) = box27928_3_gram18_run0 :=
  box27928_3_gram18_run0_eq

private def box27928_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram18_run0 0 0 1 9 (90406185272195) false).map Grid.toRows)
private def box27928_3_gram18_left : Option (Grid 12) := box27928_3_gram18_leftRows.map Grid.ofRows
private theorem box27928_3_gram18_left_eq : splitChild? row27928Orientation.signs box27928_3_gram18_run0 0 0 1 9 (90406185272195) false = box27928_3_gram18_left := by decide +kernel

private def box27928_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram18_run0 0 0 1 9 (90406185272195) true).map Grid.toRows)
private def box27928_3_gram18_right : Option (Grid 12) := box27928_3_gram18_rightRows.map Grid.ofRows
private theorem box27928_3_gram18_right_eq : splitChild? row27928Orientation.signs box27928_3_gram18_run0 0 0 1 9 (90406185272195) true = box27928_3_gram18_right := by decide +kernel

private def box27928_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram18_left.bind (run row27928Orientation.signs 32 0x43919741852194a052637192a062829132914091974194a021903210a29660927182829140919261826194a02190a062a29660928691926121908193a291926190312190))).map Grid.toRows)
private def box27928_3_gram19_run0 : Option (Grid 12) := box27928_3_gram19_run0Rows.map Grid.ofRows
private theorem box27928_3_gram19_run0_eq : (box27928_3_gram18_left.bind (run row27928Orientation.signs 32 0x43919741852194a052637192a062829132914091974194a021903210a29660927182829140919261826194a02190a062a29660928691926121908193a291926190312190)) = box27928_3_gram19_run0 := by decide +kernel

private def box27928_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram19_run0.bind (run row27928Orientation.signs 2 0x43919741))).map Grid.toRows)
private def box27928_3_gram19_run32 : Option (Grid 12) := box27928_3_gram19_run32Rows.map Grid.ofRows
private theorem box27928_3_gram19_run32_eq : (box27928_3_gram19_run0.bind (run row27928Orientation.signs 2 0x43919741)) = box27928_3_gram19_run32 := by decide +kernel

private theorem box27928_3_gram19_run : box27928_3_gram18_left.bind (run row27928Orientation.signs 34 0x43919741852194a052637192a062829132914091974194a021903210a29660927182829140919261826194a02190a062a29660928691926121908193a291926190312190) = box27928_3_gram19_run32 :=
  run_from_eq row27928Orientation.signs 32 2 0x43919741852194a052637192a062829132914091974194a021903210a29660927182829140919261826194a02190a062a29660928691926121908193a291926190312190 box27928_3_gram19_run0_eq (box27928_3_gram19_run32_eq)

private def box27928_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram19_run32 0 0 1 6 (69696066346627) false).map Grid.toRows)
private def box27928_3_gram19_left : Option (Grid 12) := box27928_3_gram19_leftRows.map Grid.ofRows
private theorem box27928_3_gram19_left_eq : splitChild? row27928Orientation.signs box27928_3_gram19_run32 0 0 1 6 (69696066346627) false = box27928_3_gram19_left := by decide +kernel

private def box27928_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_3_gram19_run32 0 0 1 6 (69696066346627) true).map Grid.toRows)
private def box27928_3_gram19_right : Option (Grid 12) := box27928_3_gram19_rightRows.map Grid.ofRows
private theorem box27928_3_gram19_right_eq : splitChild? row27928Orientation.signs box27928_3_gram19_run32 0 0 1 6 (69696066346627) true = box27928_3_gram19_right := by decide +kernel

private def box27928_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram19_left.bind (run row27928Orientation.signs 32 0xb283b2737382b372734243919421429021909420321042b7b386b6857364b283b463b65373827642649143918291429132918561926182618521532194a02190b386b6857392a062869163918561436192615261603186216021))).map Grid.toRows)
private def box27928_3_gram20_run0 : Option (Grid 12) := box27928_3_gram20_run0Rows.map Grid.ofRows
private theorem box27928_3_gram20_run0_eq : (box27928_3_gram19_left.bind (run row27928Orientation.signs 32 0xb283b2737382b372734243919421429021909420321042b7b386b6857364b283b463b65373827642649143918291429132918561926182618521532194a02190b386b6857392a062869163918561436192615261603186216021)) = box27928_3_gram20_run0 := by decide +kernel

private def box27928_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram20_run0.bind (run row27928Orientation.signs 13 0xb283b2737382b372734243919421429021909420321042b7b386))).map Grid.toRows)
private def box27928_3_gram20_run32 : Option (Grid 12) := box27928_3_gram20_run32Rows.map Grid.ofRows
private theorem box27928_3_gram20_run32_eq : (box27928_3_gram20_run0.bind (run row27928Orientation.signs 13 0xb283b2737382b372734243919421429021909420321042b7b386)) = box27928_3_gram20_run32 := by decide +kernel

private theorem box27928_3_gram20_run : box27928_3_gram19_left.bind (run row27928Orientation.signs 45 0xb283b2737382b372734243919421429021909420321042b7b386b6857364b283b463b65373827642649143918291429132918561926182618521532194a02190b386b6857392a062869163918561436192615261603186216021) = box27928_3_gram20_run32 :=
  run_from_eq row27928Orientation.signs 32 13 0xb283b2737382b372734243919421429021909420321042b7b386b6857364b283b463b65373827642649143918291429132918561926182618521532194a02190b386b6857392a062869163918561436192615261603186216021 box27928_3_gram20_run0_eq (box27928_3_gram20_run32_eq)

def box27928_3_gram20 : Tree 12 := .close 45 0xb283b2737382b372734243919421429021909420321042b7b386b6857364b283b463b65373827642649143918291429132918561926182618521532194a02190b386b6857392a062869163918561436192615261603186216021
private theorem box27928_3_gram20_checked : box27928_3_gram20.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box27928_3_gram20_run (by decide +kernel)

private def box27928_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram19_right.bind (run row27928Orientation.signs 32 0xb294b274b493b983b472b372439142913291b25194a02190b386b186b685b165736473927382a062764286916491639182914291856143619261526160318621))).map Grid.toRows)
private def box27928_3_gram21_run0 : Option (Grid 12) := box27928_3_gram21_run0Rows.map Grid.ofRows
private theorem box27928_3_gram21_run0_eq : (box27928_3_gram19_right.bind (run row27928Orientation.signs 32 0xb294b274b493b983b472b372439142913291b25194a02190b386b186b685b165736473927382a062764286916491639182914291856143619261526160318621)) = box27928_3_gram21_run0 := by decide +kernel

private theorem box27928_3_gram21_run : box27928_3_gram19_right.bind (run row27928Orientation.signs 32 0xb294b274b493b983b472b372439142913291b25194a02190b386b186b685b165736473927382a062764286916491639182914291856143619261526160318621) = box27928_3_gram21_run0 :=
  box27928_3_gram21_run0_eq

def box27928_3_gram21 : Tree 12 := .close 32 0xb294b274b493b983b472b372439142913291b25194a02190b386b186b685b165736473927382a062764286916491639182914291856143619261526160318621
private theorem box27928_3_gram21_checked : box27928_3_gram21.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box27928_3_gram21_run (by decide +kernel)

def box27928_3_gram19 : Tree 12 := .split 34 0x43919741852194a052637192a062829132914091974194a021903210a29660927182829140919261826194a02190a062a29660928691926121908193a291926190312190 1 6 (69696066346627) box27928_3_gram20 box27928_3_gram21
private theorem box27928_3_gram19_checked : box27928_3_gram19.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box27928_3_gram19_run box27928_3_gram19_left_eq box27928_3_gram19_right_eq box27928_3_gram20_checked box27928_3_gram21_checked

private def box27928_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram18_right.bind (run row27928Orientation.signs 32 0x917471929472913242913291978197419721872187a094a0321071a471827082a762a162a0629261826121303210a2966192609286918291329180919261213032108193a291329190312190))).map Grid.toRows)
private def box27928_3_gram22_run0 : Option (Grid 12) := box27928_3_gram22_run0Rows.map Grid.ofRows
private theorem box27928_3_gram22_run0_eq : (box27928_3_gram18_right.bind (run row27928Orientation.signs 32 0x917471929472913242913291978197419721872187a094a0321071a471827082a762a162a0629261826121303210a2966192609286918291329180919261213032108193a291329190312190)) = box27928_3_gram22_run0 := by decide +kernel

private def box27928_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_3_gram22_run0.bind (run row27928Orientation.signs 6 0x917471929472913242913291))).map Grid.toRows)
private def box27928_3_gram22_run32 : Option (Grid 12) := box27928_3_gram22_run32Rows.map Grid.ofRows
private theorem box27928_3_gram22_run32_eq : (box27928_3_gram22_run0.bind (run row27928Orientation.signs 6 0x917471929472913242913291)) = box27928_3_gram22_run32 := by decide +kernel

private theorem box27928_3_gram22_run : box27928_3_gram18_right.bind (run row27928Orientation.signs 38 0x917471929472913242913291978197419721872187a094a0321071a471827082a762a162a0629261826121303210a2966192609286918291329180919261213032108193a291329190312190) = box27928_3_gram22_run32 :=
  run_from_eq row27928Orientation.signs 32 6 0x917471929472913242913291978197419721872187a094a0321071a471827082a762a162a0629261826121303210a2966192609286918291329180919261213032108193a291329190312190 box27928_3_gram22_run0_eq (box27928_3_gram22_run32_eq)

def box27928_3_gram22 : Tree 12 := .close 38 0x917471929472913242913291978197419721872187a094a0321071a471827082a762a162a0629261826121303210a2966192609286918291329180919261213032108193a291329190312190
private theorem box27928_3_gram22_checked : box27928_3_gram22.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box27928_3_gram22_run (by decide +kernel)

def box27928_3_gram18 : Tree 12 := .split 1 0x6031 1 9 (90406185272195) box27928_3_gram19 box27928_3_gram22
private theorem box27928_3_gram18_checked : box27928_3_gram18.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box27928_3_gram18_run box27928_3_gram18_left_eq box27928_3_gram18_right_eq box27928_3_gram19_checked box27928_3_gram22_checked

def box27928_3_gram12 : Tree 12 := .split 1 0x9031 1 6 (52073465949965) box27928_3_gram13 box27928_3_gram18
private theorem box27928_3_gram12_checked : box27928_3_gram12.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27928_3_gram12_run box27928_3_gram12_left_eq box27928_3_gram12_right_eq box27928_3_gram13_checked box27928_3_gram18_checked

def box27928_3_gram2 : Tree 12 := .split 0 0x0 1 9 (67434296973385) box27928_3_gram3 box27928_3_gram12
theorem box27928_3_gram2_checked : box27928_3_gram2.checkToFrom row27928Orientation.signs (fun _ => false) box27928_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27928_3_gram2_run box27928_3_gram2_left_eq box27928_3_gram2_right_eq box27928_3_gram3_checked box27928_3_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
