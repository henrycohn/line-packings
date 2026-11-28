module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box04.Bounds

/-! # Gram checks for row 27928 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_4_gram2_run : box27928_4_gram1_left.bind (run row27928Orientation.signs 0 0x0) = box27928_4_gram1_left :=
  run_from_zero row27928Orientation.signs 0 box27928_4_gram1_left

private def box27928_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram1_left 0 0 1 9 (68282247473649) false).map Grid.toRows)
private def box27928_4_gram2_left : Option (Grid 12) := box27928_4_gram2_leftRows.map Grid.ofRows
private theorem box27928_4_gram2_left_eq : splitChild? row27928Orientation.signs box27928_4_gram1_left 0 0 1 9 (68282247473649) false = box27928_4_gram2_left := by decide +kernel

private def box27928_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram1_left 0 0 1 9 (68282247473649) true).map Grid.toRows)
private def box27928_4_gram2_right : Option (Grid 12) := box27928_4_gram2_rightRows.map Grid.ofRows
private theorem box27928_4_gram2_right_eq : splitChild? row27928Orientation.signs box27928_4_gram1_left 0 0 1 9 (68282247473649) true = box27928_4_gram2_right := by decide +kernel

private theorem box27928_4_gram3_run : box27928_4_gram2_left.bind (run row27928Orientation.signs 0 0x0) = box27928_4_gram2_left :=
  run_from_zero row27928Orientation.signs 0 box27928_4_gram2_left

private def box27928_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram2_left 0 0 1 6 (53100517723404) false).map Grid.toRows)
private def box27928_4_gram3_left : Option (Grid 12) := box27928_4_gram3_leftRows.map Grid.ofRows
private theorem box27928_4_gram3_left_eq : splitChild? row27928Orientation.signs box27928_4_gram2_left 0 0 1 6 (53100517723404) false = box27928_4_gram3_left := by decide +kernel

private def box27928_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram2_left 0 0 1 6 (53100517723404) true).map Grid.toRows)
private def box27928_4_gram3_right : Option (Grid 12) := box27928_4_gram3_rightRows.map Grid.ofRows
private theorem box27928_4_gram3_right_eq : splitChild? row27928Orientation.signs box27928_4_gram2_left 0 0 1 6 (53100517723404) true = box27928_4_gram3_right := by decide +kernel

private def box27928_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram3_left.bind (run row27928Orientation.signs 32 0xb398b986b186a186a08680b3b983b08390838163b65394a180919261b0516021219063b8b398b986b186a18680b3b98390838163b6538691809192615061b0516031b398b986b18680b3b9838163b653b051219063b8b398b986b186b983b653869150616031b398b983b398b986b9838163b65363b8b398b9838691b398b98681638691))).map Grid.toRows)
private def box27928_4_gram4_run0 : Option (Grid 12) := box27928_4_gram4_run0Rows.map Grid.ofRows
private theorem box27928_4_gram4_run0_eq : (box27928_4_gram3_left.bind (run row27928Orientation.signs 32 0xb398b986b186a186a08680b3b983b08390838163b65394a180919261b0516021219063b8b398b986b186a18680b3b98390838163b6538691809192615061b0516031b398b986b18680b3b9838163b653b051219063b8b398b986b186b983b653869150616031b398b983b398b986b9838163b65363b8b398b9838691b398b98681638691)) = box27928_4_gram4_run0 := by decide +kernel

private def box27928_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram4_run0.bind (run row27928Orientation.signs 32 0xb398b986b186a186a08680b3b983b08390838163b65394a180919261b0516021219063b8b398b986b186a18680b3b98390838163b6538691809192615061b0516031b398))).map Grid.toRows)
private def box27928_4_gram4_run32 : Option (Grid 12) := box27928_4_gram4_run32Rows.map Grid.ofRows
private theorem box27928_4_gram4_run32_eq : (box27928_4_gram4_run0.bind (run row27928Orientation.signs 32 0xb398b986b186a186a08680b3b983b08390838163b65394a180919261b0516021219063b8b398b986b186a18680b3b98390838163b6538691809192615061b0516031b398)) = box27928_4_gram4_run32 := by decide +kernel

private def box27928_4_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram4_run32.bind (run row27928Orientation.signs 2 0xb398b986))).map Grid.toRows)
private def box27928_4_gram4_run64 : Option (Grid 12) := box27928_4_gram4_run64Rows.map Grid.ofRows
private theorem box27928_4_gram4_run64_eq : (box27928_4_gram4_run32.bind (run row27928Orientation.signs 2 0xb398b986)) = box27928_4_gram4_run64 := by decide +kernel

private theorem box27928_4_gram4_run : box27928_4_gram3_left.bind (run row27928Orientation.signs 66 0xb398b986b186a186a08680b3b983b08390838163b65394a180919261b0516021219063b8b398b986b186a18680b3b98390838163b6538691809192615061b0516031b398b986b18680b3b9838163b653b051219063b8b398b986b186b983b653869150616031b398b983b398b986b9838163b65363b8b398b9838691b398b98681638691) = box27928_4_gram4_run64 :=
  run_from_eq row27928Orientation.signs 32 34 0xb398b986b186a186a08680b3b983b08390838163b65394a180919261b0516021219063b8b398b986b186a18680b3b98390838163b6538691809192615061b0516031b398b986b18680b3b9838163b653b051219063b8b398b986b186b983b653869150616031b398b983b398b986b9838163b65363b8b398b9838691b398b98681638691 box27928_4_gram4_run0_eq (run_from_eq row27928Orientation.signs 32 2 0xb398b986b186a186a08680b3b983b08390838163b65394a180919261b0516021219063b8b398b986b186a18680b3b98390838163b6538691809192615061b0516031b398 box27928_4_gram4_run32_eq (box27928_4_gram4_run64_eq))

private def box27928_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram4_run64 0 0 1 9 (45390111607061) false).map Grid.toRows)
private def box27928_4_gram4_left : Option (Grid 12) := box27928_4_gram4_leftRows.map Grid.ofRows
private theorem box27928_4_gram4_left_eq : splitChild? row27928Orientation.signs box27928_4_gram4_run64 0 0 1 9 (45390111607061) false = box27928_4_gram4_left := by decide +kernel

private def box27928_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram4_run64 0 0 1 9 (45390111607061) true).map Grid.toRows)
private def box27928_4_gram4_right : Option (Grid 12) := box27928_4_gram4_rightRows.map Grid.ofRows
private theorem box27928_4_gram4_right_eq : splitChild? row27928Orientation.signs box27928_4_gram4_run64 0 0 1 9 (45390111607061) true = box27928_4_gram4_right := by decide +kernel

private def box27928_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram4_left.bind (run row27928Orientation.signs 22 0x942194a04290219042b7a08680b3b2839083608394a1869163918291a091809192613261b051b49021903210))).map Grid.toRows)
private def box27928_4_gram5_run0 : Option (Grid 12) := box27928_4_gram5_run0Rows.map Grid.ofRows
private theorem box27928_4_gram5_run0_eq : (box27928_4_gram4_left.bind (run row27928Orientation.signs 22 0x942194a04290219042b7a08680b3b2839083608394a1869163918291a091809192613261b051b49021903210)) = box27928_4_gram5_run0 := by decide +kernel

private theorem box27928_4_gram5_run : box27928_4_gram4_left.bind (run row27928Orientation.signs 22 0x942194a04290219042b7a08680b3b2839083608394a1869163918291a091809192613261b051b49021903210) = box27928_4_gram5_run0 :=
  box27928_4_gram5_run0_eq

def box27928_4_gram5 : Tree 12 := .close 22 0x942194a04290219042b7a08680b3b2839083608394a1869163918291a091809192613261b051b49021903210
private theorem box27928_4_gram5_checked : box27928_4_gram5.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27928_4_gram5_run (by decide +kernel)

private def box27928_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram4_right.bind (run row27928Orientation.signs 23 0xb094b47242914091b251b05194a0b290219042b7b1868193b283b0838291a0918091926152619031b49021903210))).map Grid.toRows)
private def box27928_4_gram6_run0 : Option (Grid 12) := box27928_4_gram6_run0Rows.map Grid.ofRows
private theorem box27928_4_gram6_run0_eq : (box27928_4_gram4_right.bind (run row27928Orientation.signs 23 0xb094b47242914091b251b05194a0b290219042b7b1868193b283b0838291a0918091926152619031b49021903210)) = box27928_4_gram6_run0 := by decide +kernel

private theorem box27928_4_gram6_run : box27928_4_gram4_right.bind (run row27928Orientation.signs 23 0xb094b47242914091b251b05194a0b290219042b7b1868193b283b0838291a0918091926152619031b49021903210) = box27928_4_gram6_run0 :=
  box27928_4_gram6_run0_eq

def box27928_4_gram6 : Tree 12 := .close 23 0xb094b47242914091b251b05194a0b290219042b7b1868193b283b0838291a0918091926152619031b49021903210
private theorem box27928_4_gram6_checked : box27928_4_gram6.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box27928_4_gram6_run (by decide +kernel)

def box27928_4_gram4 : Tree 12 := .split 66 0xb398b986b186a186a08680b3b983b08390838163b65394a180919261b0516021219063b8b398b986b186a18680b3b98390838163b6538691809192615061b0516031b398b986b18680b3b9838163b653b051219063b8b398b986b186b983b653869150616031b398b983b398b986b9838163b65363b8b398b9838691b398b98681638691 1 9 (45390111607061) box27928_4_gram5 box27928_4_gram6
private theorem box27928_4_gram4_checked : box27928_4_gram4.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box27928_4_gram4_run box27928_4_gram4_left_eq box27928_4_gram4_right_eq box27928_4_gram5_checked box27928_4_gram6_checked

private theorem box27928_4_gram7_run : box27928_4_gram3_right.bind (run row27928Orientation.signs 0 0x0) = box27928_4_gram3_right :=
  run_from_zero row27928Orientation.signs 0 box27928_4_gram3_right

private def box27928_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram3_right 0 0 1 9 (45390111607061) false).map Grid.toRows)
private def box27928_4_gram7_left : Option (Grid 12) := box27928_4_gram7_leftRows.map Grid.ofRows
private theorem box27928_4_gram7_left_eq : splitChild? row27928Orientation.signs box27928_4_gram3_right 0 0 1 9 (45390111607061) false = box27928_4_gram7_left := by decide +kernel

private def box27928_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram3_right 0 0 1 9 (45390111607061) true).map Grid.toRows)
private def box27928_4_gram7_right : Option (Grid 12) := box27928_4_gram7_rightRows.map Grid.ofRows
private theorem box27928_4_gram7_right_eq : splitChild? row27928Orientation.signs box27928_4_gram3_right 0 0 1 9 (45390111607061) true = box27928_4_gram7_right := by decide +kernel

private def box27928_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram7_left.bind (run row27928Orientation.signs 31 0xb398b986b9839083b6533210b398b986b983b6532190b398b986b983b653b398b986b983b65394a18691a0918091a031b398a196b986b685819385638691))).map Grid.toRows)
private def box27928_4_gram8_run0 : Option (Grid 12) := box27928_4_gram8_run0Rows.map Grid.ofRows
private theorem box27928_4_gram8_run0_eq : (box27928_4_gram7_left.bind (run row27928Orientation.signs 31 0xb398b986b9839083b6533210b398b986b983b6532190b398b986b983b653b398b986b983b65394a18691a0918091a031b398a196b986b685819385638691)) = box27928_4_gram8_run0 := by decide +kernel

private theorem box27928_4_gram8_run : box27928_4_gram7_left.bind (run row27928Orientation.signs 31 0xb398b986b9839083b6533210b398b986b983b6532190b398b986b983b653b398b986b983b65394a18691a0918091a031b398a196b986b685819385638691) = box27928_4_gram8_run0 :=
  box27928_4_gram8_run0_eq

private def box27928_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram8_run0 0 0 1 6 (70698306621151) false).map Grid.toRows)
private def box27928_4_gram8_left : Option (Grid 12) := box27928_4_gram8_leftRows.map Grid.ofRows
private theorem box27928_4_gram8_left_eq : splitChild? row27928Orientation.signs box27928_4_gram8_run0 0 0 1 6 (70698306621151) false = box27928_4_gram8_left := by decide +kernel

private def box27928_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram8_run0 0 0 1 6 (70698306621151) true).map Grid.toRows)
private def box27928_4_gram8_right : Option (Grid 12) := box27928_4_gram8_rightRows.map Grid.ofRows
private theorem box27928_4_gram8_right_eq : splitChild? row27928Orientation.signs box27928_4_gram8_run0 0 0 1 6 (70698306621151) true = box27928_4_gram8_right := by decide +kernel

private def box27928_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram8_left.bind (run row27928Orientation.signs 21 0x942142b7b28394a1829142913261b490219063b8b398a196b986b983b083b053869192615061603194a0))).map Grid.toRows)
private def box27928_4_gram9_run0 : Option (Grid 12) := box27928_4_gram9_run0Rows.map Grid.ofRows
private theorem box27928_4_gram9_run0_eq : (box27928_4_gram8_left.bind (run row27928Orientation.signs 21 0x942142b7b28394a1829142913261b490219063b8b398a196b986b983b083b053869192615061603194a0)) = box27928_4_gram9_run0 := by decide +kernel

private theorem box27928_4_gram9_run : box27928_4_gram8_left.bind (run row27928Orientation.signs 21 0x942142b7b28394a1829142913261b490219063b8b398a196b986b983b083b053869192615061603194a0) = box27928_4_gram9_run0 :=
  box27928_4_gram9_run0_eq

def box27928_4_gram9 : Tree 12 := .close 21 0x942142b7b28394a1829142913261b490219063b8b398a196b986b983b083b053869192615061603194a0
private theorem box27928_4_gram9_checked : box27928_4_gram9.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box27928_4_gram9_run (by decide +kernel)

private def box27928_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram8_right.bind (run row27928Orientation.signs 30 0x9421942042b7b253429140915361b49063a9b398b986b983b65394a1a3915361b05163b8b398a196b986b186b983b083b65386918091526150616031))).map Grid.toRows)
private def box27928_4_gram10_run0 : Option (Grid 12) := box27928_4_gram10_run0Rows.map Grid.ofRows
private theorem box27928_4_gram10_run0_eq : (box27928_4_gram8_right.bind (run row27928Orientation.signs 30 0x9421942042b7b253429140915361b49063a9b398b986b983b65394a1a3915361b05163b8b398a196b986b186b983b083b65386918091526150616031)) = box27928_4_gram10_run0 := by decide +kernel

private theorem box27928_4_gram10_run : box27928_4_gram8_right.bind (run row27928Orientation.signs 30 0x9421942042b7b253429140915361b49063a9b398b986b983b65394a1a3915361b05163b8b398a196b986b186b983b083b65386918091526150616031) = box27928_4_gram10_run0 :=
  box27928_4_gram10_run0_eq

def box27928_4_gram10 : Tree 12 := .close 30 0x9421942042b7b253429140915361b49063a9b398b986b983b65394a1a3915361b05163b8b398a196b986b186b983b083b65386918091526150616031
private theorem box27928_4_gram10_checked : box27928_4_gram10.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box27928_4_gram10_run (by decide +kernel)

def box27928_4_gram8 : Tree 12 := .split 31 0xb398b986b9839083b6533210b398b986b983b6532190b398b986b983b653b398b986b983b65394a18691a0918091a031b398a196b986b685819385638691 1 6 (70698306621151) box27928_4_gram9 box27928_4_gram10
private theorem box27928_4_gram8_checked : box27928_4_gram8.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box27928_4_gram8_run box27928_4_gram8_left_eq box27928_4_gram8_right_eq box27928_4_gram9_checked box27928_4_gram10_checked

private def box27928_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram7_right.bind (run row27928Orientation.signs 32 0x409194a09083a0628091409194a0a2969083a09180914091926194a021909083a06280916091a296b0839083608394a18691a2918091926195212190a1968193526190312190))).map Grid.toRows)
private def box27928_4_gram11_run0 : Option (Grid 12) := box27928_4_gram11_run0Rows.map Grid.ofRows
private theorem box27928_4_gram11_run0_eq : (box27928_4_gram7_right.bind (run row27928Orientation.signs 32 0x409194a09083a0628091409194a0a2969083a09180914091926194a021909083a06280916091a296b0839083608394a18691a2918091926195212190a1968193526190312190)) = box27928_4_gram11_run0 := by decide +kernel

private def box27928_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram11_run0.bind (run row27928Orientation.signs 3 0x409194a09083))).map Grid.toRows)
private def box27928_4_gram11_run32 : Option (Grid 12) := box27928_4_gram11_run32Rows.map Grid.ofRows
private theorem box27928_4_gram11_run32_eq : (box27928_4_gram11_run0.bind (run row27928Orientation.signs 3 0x409194a09083)) = box27928_4_gram11_run32 := by decide +kernel

private theorem box27928_4_gram11_run : box27928_4_gram7_right.bind (run row27928Orientation.signs 35 0x409194a09083a0628091409194a0a2969083a09180914091926194a021909083a06280916091a296b0839083608394a18691a2918091926195212190a1968193526190312190) = box27928_4_gram11_run32 :=
  run_from_eq row27928Orientation.signs 32 3 0x409194a09083a0628091409194a0a2969083a09180914091926194a021909083a06280916091a296b0839083608394a18691a2918091926195212190a1968193526190312190 box27928_4_gram11_run0_eq (box27928_4_gram11_run32_eq)

private def box27928_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram11_run32 0 0 1 6 (70698306621151) false).map Grid.toRows)
private def box27928_4_gram11_left : Option (Grid 12) := box27928_4_gram11_leftRows.map Grid.ofRows
private theorem box27928_4_gram11_left_eq : splitChild? row27928Orientation.signs box27928_4_gram11_run32 0 0 1 6 (70698306621151) false = box27928_4_gram11_left := by decide +kernel

private def box27928_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram11_run32 0 0 1 6 (70698306621151) true).map Grid.toRows)
private def box27928_4_gram11_right : Option (Grid 12) := box27928_4_gram11_rightRows.map Grid.ofRows
private theorem box27928_4_gram11_right_eq : splitChild? row27928Orientation.signs box27928_4_gram11_run32 0 0 1 6 (70698306621151) true = box27928_4_gram11_right := by decide +kernel

private def box27928_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram11_left.bind (run row27928Orientation.signs 30 0x42b7b28382914291329194a0b490b398b986b695b9834091b05194a03210b398b986b186b695b983a0915061b398a196b986b6858691609195618561))).map Grid.toRows)
private def box27928_4_gram12_run0 : Option (Grid 12) := box27928_4_gram12_run0Rows.map Grid.ofRows
private theorem box27928_4_gram12_run0_eq : (box27928_4_gram11_left.bind (run row27928Orientation.signs 30 0x42b7b28382914291329194a0b490b398b986b695b9834091b05194a03210b398b986b186b695b983a0915061b398a196b986b6858691609195618561)) = box27928_4_gram12_run0 := by decide +kernel

private theorem box27928_4_gram12_run : box27928_4_gram11_left.bind (run row27928Orientation.signs 30 0x42b7b28382914291329194a0b490b398b986b695b9834091b05194a03210b398b986b186b695b983a0915061b398a196b986b6858691609195618561) = box27928_4_gram12_run0 :=
  box27928_4_gram12_run0_eq

def box27928_4_gram12 : Tree 12 := .close 30 0x42b7b28382914291329194a0b490b398b986b695b9834091b05194a03210b398b986b186b695b983a0915061b398a196b986b6858691609195618561
private theorem box27928_4_gram12_checked : box27928_4_gram12.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box27928_4_gram12_run (by decide +kernel)

private def box27928_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram11_right.bind (run row27928Orientation.signs 32 0x942042b7b28382913291409194a0b49021903210b386b983b653a06240915361b05194a063a9a296b386b186b685a062a3914091856192615061852194a02190a296a196a3869083a06286916391829180916091409192615261603194a02190))).map Grid.toRows)
private def box27928_4_gram13_run0 : Option (Grid 12) := box27928_4_gram13_run0Rows.map Grid.ofRows
private theorem box27928_4_gram13_run0_eq : (box27928_4_gram11_right.bind (run row27928Orientation.signs 32 0x942042b7b28382913291409194a0b49021903210b386b983b653a06240915361b05194a063a9a296b386b186b685a062a3914091856192615061852194a02190a296a196a3869083a06286916391829180916091409192615261603194a02190)) = box27928_4_gram13_run0 := by decide +kernel

private def box27928_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram13_run0.bind (run row27928Orientation.signs 16 0x942042b7b28382913291409194a0b49021903210b386b983b653a06240915361))).map Grid.toRows)
private def box27928_4_gram13_run32 : Option (Grid 12) := box27928_4_gram13_run32Rows.map Grid.ofRows
private theorem box27928_4_gram13_run32_eq : (box27928_4_gram13_run0.bind (run row27928Orientation.signs 16 0x942042b7b28382913291409194a0b49021903210b386b983b653a06240915361)) = box27928_4_gram13_run32 := by decide +kernel

private theorem box27928_4_gram13_run : box27928_4_gram11_right.bind (run row27928Orientation.signs 48 0x942042b7b28382913291409194a0b49021903210b386b983b653a06240915361b05194a063a9a296b386b186b685a062a3914091856192615061852194a02190a296a196a3869083a06286916391829180916091409192615261603194a02190) = box27928_4_gram13_run32 :=
  run_from_eq row27928Orientation.signs 32 16 0x942042b7b28382913291409194a0b49021903210b386b983b653a06240915361b05194a063a9a296b386b186b685a062a3914091856192615061852194a02190a296a196a3869083a06286916391829180916091409192615261603194a02190 box27928_4_gram13_run0_eq (box27928_4_gram13_run32_eq)

def box27928_4_gram13 : Tree 12 := .close 48 0x942042b7b28382913291409194a0b49021903210b386b983b653a06240915361b05194a063a9a296b386b186b685a062a3914091856192615061852194a02190a296a196a3869083a06286916391829180916091409192615261603194a02190
private theorem box27928_4_gram13_checked : box27928_4_gram13.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box27928_4_gram13_run (by decide +kernel)

def box27928_4_gram11 : Tree 12 := .split 35 0x409194a09083a0628091409194a0a2969083a09180914091926194a021909083a06280916091a296b0839083608394a18691a2918091926195212190a1968193526190312190 1 6 (70698306621151) box27928_4_gram12 box27928_4_gram13
private theorem box27928_4_gram11_checked : box27928_4_gram11.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box27928_4_gram11_run box27928_4_gram11_left_eq box27928_4_gram11_right_eq box27928_4_gram12_checked box27928_4_gram13_checked

def box27928_4_gram7 : Tree 12 := .split 0 0x0 1 9 (45390111607061) box27928_4_gram8 box27928_4_gram11
private theorem box27928_4_gram7_checked : box27928_4_gram7.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box27928_4_gram7_run box27928_4_gram7_left_eq box27928_4_gram7_right_eq box27928_4_gram8_checked box27928_4_gram11_checked

def box27928_4_gram3 : Tree 12 := .split 0 0x0 1 6 (53100517723404) box27928_4_gram4 box27928_4_gram7
private theorem box27928_4_gram3_checked : box27928_4_gram3.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box27928_4_gram3_run box27928_4_gram3_left_eq box27928_4_gram3_right_eq box27928_4_gram4_checked box27928_4_gram7_checked

private def box27928_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram2_right.bind (run row27928Orientation.signs 1 0x9031))).map Grid.toRows)
private def box27928_4_gram14_run0 : Option (Grid 12) := box27928_4_gram14_run0Rows.map Grid.ofRows
private theorem box27928_4_gram14_run0_eq : (box27928_4_gram2_right.bind (run row27928Orientation.signs 1 0x9031)) = box27928_4_gram14_run0 := by decide +kernel

private theorem box27928_4_gram14_run : box27928_4_gram2_right.bind (run row27928Orientation.signs 1 0x9031) = box27928_4_gram14_run0 :=
  box27928_4_gram14_run0_eq

private def box27928_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram14_run0 0 0 1 6 (53100517723404) false).map Grid.toRows)
private def box27928_4_gram14_left : Option (Grid 12) := box27928_4_gram14_leftRows.map Grid.ofRows
private theorem box27928_4_gram14_left_eq : splitChild? row27928Orientation.signs box27928_4_gram14_run0 0 0 1 6 (53100517723404) false = box27928_4_gram14_left := by decide +kernel

private def box27928_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram14_run0 0 0 1 6 (53100517723404) true).map Grid.toRows)
private def box27928_4_gram14_right : Option (Grid 12) := box27928_4_gram14_rightRows.map Grid.ofRows
private theorem box27928_4_gram14_right_eq : splitChild? row27928Orientation.signs box27928_4_gram14_run0 0 0 1 6 (53100517723404) true = box27928_4_gram14_right := by decide +kernel

private def box27928_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram14_left.bind (run row27928Orientation.signs 1 0x6031))).map Grid.toRows)
private def box27928_4_gram15_run0 : Option (Grid 12) := box27928_4_gram15_run0Rows.map Grid.ofRows
private theorem box27928_4_gram15_run0_eq : (box27928_4_gram14_left.bind (run row27928Orientation.signs 1 0x6031)) = box27928_4_gram15_run0 := by decide +kernel

private theorem box27928_4_gram15_run : box27928_4_gram14_left.bind (run row27928Orientation.signs 1 0x6031) = box27928_4_gram15_run0 :=
  box27928_4_gram15_run0_eq

private def box27928_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram15_run0 0 0 1 9 (91174383340237) false).map Grid.toRows)
private def box27928_4_gram15_left : Option (Grid 12) := box27928_4_gram15_leftRows.map Grid.ofRows
private theorem box27928_4_gram15_left_eq : splitChild? row27928Orientation.signs box27928_4_gram15_run0 0 0 1 9 (91174383340237) false = box27928_4_gram15_left := by decide +kernel

private def box27928_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram15_run0 0 0 1 9 (91174383340237) true).map Grid.toRows)
private def box27928_4_gram15_right : Option (Grid 12) := box27928_4_gram15_rightRows.map Grid.ofRows
private theorem box27928_4_gram15_right_eq : splitChild? row27928Orientation.signs box27928_4_gram15_run0 0 0 1 9 (91174383340237) true = box27928_4_gram15_right := by decide +kernel

private def box27928_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram15_left.bind (run row27928Orientation.signs 18 0x409194a084934391409194a094a18691a0918091a0812190a196a0968193b08380919031))).map Grid.toRows)
private def box27928_4_gram16_run0 : Option (Grid 12) := box27928_4_gram16_run0Rows.map Grid.ofRows
private theorem box27928_4_gram16_run0_eq : (box27928_4_gram15_left.bind (run row27928Orientation.signs 18 0x409194a084934391409194a094a18691a0918091a0812190a196a0968193b08380919031)) = box27928_4_gram16_run0 := by decide +kernel

private theorem box27928_4_gram16_run : box27928_4_gram15_left.bind (run row27928Orientation.signs 18 0x409194a084934391409194a094a18691a0918091a0812190a196a0968193b08380919031) = box27928_4_gram16_run0 :=
  box27928_4_gram16_run0_eq

private def box27928_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram16_run0 0 0 1 6 (35502728825657) false).map Grid.toRows)
private def box27928_4_gram16_left : Option (Grid 12) := box27928_4_gram16_leftRows.map Grid.ofRows
private theorem box27928_4_gram16_left_eq : splitChild? row27928Orientation.signs box27928_4_gram16_run0 0 0 1 6 (35502728825657) false = box27928_4_gram16_left := by decide +kernel

private def box27928_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram16_run0 0 0 1 6 (35502728825657) true).map Grid.toRows)
private def box27928_4_gram16_right : Option (Grid 12) := box27928_4_gram16_rightRows.map Grid.ofRows
private theorem box27928_4_gram16_right_eq : splitChild? row27928Orientation.signs box27928_4_gram16_run0 0 0 1 6 (35502728825657) true = box27928_4_gram16_right := by decide +kernel

private def box27928_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram16_left.bind (run row27928Orientation.signs 10 0x9163635163b8b398b9866193b653869153616351))).map Grid.toRows)
private def box27928_4_gram17_run0 : Option (Grid 12) := box27928_4_gram17_run0Rows.map Grid.ofRows
private theorem box27928_4_gram17_run0_eq : (box27928_4_gram16_left.bind (run row27928Orientation.signs 10 0x9163635163b8b398b9866193b653869153616351)) = box27928_4_gram17_run0 := by decide +kernel

private theorem box27928_4_gram17_run : box27928_4_gram16_left.bind (run row27928Orientation.signs 10 0x9163635163b8b398b9866193b653869153616351) = box27928_4_gram17_run0 :=
  box27928_4_gram17_run0_eq

def box27928_4_gram17 : Tree 12 := .close 10 0x9163635163b8b398b9866193b653869153616351
private theorem box27928_4_gram17_checked : box27928_4_gram17.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box27928_4_gram17_run (by decide +kernel)

private def box27928_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram16_right.bind (run row27928Orientation.signs 32 0x827484728742849194a08790974097b884b742b7b983b283a0628732b4904290b940b398a2967364b9837392738276426491439142913291b3819261b051974194a02190b940321063a971a4b18271827082a062a391a291a091926182615061b251b0516031602142902190a196a386b186b68586916391856143619261526150616031))).map Grid.toRows)
private def box27928_4_gram18_run0 : Option (Grid 12) := box27928_4_gram18_run0Rows.map Grid.ofRows
private theorem box27928_4_gram18_run0_eq : (box27928_4_gram16_right.bind (run row27928Orientation.signs 32 0x827484728742849194a08790974097b884b742b7b983b283a0628732b4904290b940b398a2967364b9837392738276426491439142913291b3819261b051974194a02190b940321063a971a4b18271827082a062a391a291a091926182615061b251b0516031602142902190a196a386b186b68586916391856143619261526150616031)) = box27928_4_gram18_run0 := by decide +kernel

private def box27928_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram18_run0.bind (run row27928Orientation.signs 32 0x827484728742849194a08790974097b884b742b7b983b283a0628732b4904290b940b398a2967364b9837392738276426491439142913291b3819261b051974194a02190))).map Grid.toRows)
private def box27928_4_gram18_run32 : Option (Grid 12) := box27928_4_gram18_run32Rows.map Grid.ofRows
private theorem box27928_4_gram18_run32_eq : (box27928_4_gram18_run0.bind (run row27928Orientation.signs 32 0x827484728742849194a08790974097b884b742b7b983b283a0628732b4904290b940b398a2967364b9837392738276426491439142913291b3819261b051974194a02190)) = box27928_4_gram18_run32 := by decide +kernel

private def box27928_4_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram18_run32.bind (run row27928Orientation.signs 2 0x82748472))).map Grid.toRows)
private def box27928_4_gram18_run64 : Option (Grid 12) := box27928_4_gram18_run64Rows.map Grid.ofRows
private theorem box27928_4_gram18_run64_eq : (box27928_4_gram18_run32.bind (run row27928Orientation.signs 2 0x82748472)) = box27928_4_gram18_run64 := by decide +kernel

private theorem box27928_4_gram18_run : box27928_4_gram16_right.bind (run row27928Orientation.signs 66 0x827484728742849194a08790974097b884b742b7b983b283a0628732b4904290b940b398a2967364b9837392738276426491439142913291b3819261b051974194a02190b940321063a971a4b18271827082a062a391a291a091926182615061b251b0516031602142902190a196a386b186b68586916391856143619261526150616031) = box27928_4_gram18_run64 :=
  run_from_eq row27928Orientation.signs 32 34 0x827484728742849194a08790974097b884b742b7b983b283a0628732b4904290b940b398a2967364b9837392738276426491439142913291b3819261b051974194a02190b940321063a971a4b18271827082a062a391a291a091926182615061b251b0516031602142902190a196a386b186b68586916391856143619261526150616031 box27928_4_gram18_run0_eq (run_from_eq row27928Orientation.signs 32 2 0x827484728742849194a08790974097b884b742b7b983b283a0628732b4904290b940b398a2967364b9837392738276426491439142913291b3819261b051974194a02190 box27928_4_gram18_run32_eq (box27928_4_gram18_run64_eq))

def box27928_4_gram18 : Tree 12 := .close 66 0x827484728742849194a08790974097b884b742b7b983b283a0628732b4904290b940b398a2967364b9837392738276426491439142913291b3819261b051974194a02190b940321063a971a4b18271827082a062a391a291a091926182615061b251b0516031602142902190a196a386b186b68586916391856143619261526150616031
private theorem box27928_4_gram18_checked : box27928_4_gram18.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27928_4_gram18_run (by decide +kernel)

def box27928_4_gram16 : Tree 12 := .split 18 0x409194a084934391409194a094a18691a0918091a0812190a196a0968193b08380919031 1 6 (35502728825657) box27928_4_gram17 box27928_4_gram18
private theorem box27928_4_gram16_checked : box27928_4_gram16.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box27928_4_gram16_run box27928_4_gram16_left_eq box27928_4_gram16_right_eq box27928_4_gram17_checked box27928_4_gram18_checked

private def box27928_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram15_right.bind (run row27928Orientation.signs 32 0x428784918291429187619231762194a02130321071a4819376a27182a762a162a0629132829121303210a296609232919231602121303210849343913291409194a021303210a0628691a2913291a091a08121303210a196a096819332918091903160212190))).map Grid.toRows)
private def box27928_4_gram19_run0 : Option (Grid 12) := box27928_4_gram19_run0Rows.map Grid.ofRows
private theorem box27928_4_gram19_run0_eq : (box27928_4_gram15_right.bind (run row27928Orientation.signs 32 0x428784918291429187619231762194a02130321071a4819376a27182a762a162a0629132829121303210a296609232919231602121303210849343913291409194a021303210a0628691a2913291a091a08121303210a196a096819332918091903160212190)) = box27928_4_gram19_run0 := by decide +kernel

private def box27928_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram19_run0.bind (run row27928Orientation.signs 19 0x428784918291429187619231762194a02130321071a4819376a27182a762a162a06291328291))).map Grid.toRows)
private def box27928_4_gram19_run32 : Option (Grid 12) := box27928_4_gram19_run32Rows.map Grid.ofRows
private theorem box27928_4_gram19_run32_eq : (box27928_4_gram19_run0.bind (run row27928Orientation.signs 19 0x428784918291429187619231762194a02130321071a4819376a27182a762a162a06291328291)) = box27928_4_gram19_run32 := by decide +kernel

private theorem box27928_4_gram19_run : box27928_4_gram15_right.bind (run row27928Orientation.signs 51 0x428784918291429187619231762194a02130321071a4819376a27182a762a162a0629132829121303210a296609232919231602121303210849343913291409194a021303210a0628691a2913291a091a08121303210a196a096819332918091903160212190) = box27928_4_gram19_run32 :=
  run_from_eq row27928Orientation.signs 32 19 0x428784918291429187619231762194a02130321071a4819376a27182a762a162a0629132829121303210a296609232919231602121303210849343913291409194a021303210a0628691a2913291a091a08121303210a196a096819332918091903160212190 box27928_4_gram19_run0_eq (box27928_4_gram19_run32_eq)

def box27928_4_gram19 : Tree 12 := .close 51 0x428784918291429187619231762194a02130321071a4819376a27182a762a162a0629132829121303210a296609232919231602121303210849343913291409194a021303210a0628691a2913291a091a08121303210a196a096819332918091903160212190
private theorem box27928_4_gram19_checked : box27928_4_gram19.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box27928_4_gram19_run (by decide +kernel)

def box27928_4_gram15 : Tree 12 := .split 1 0x6031 1 9 (91174383340237) box27928_4_gram16 box27928_4_gram19
private theorem box27928_4_gram15_checked : box27928_4_gram15.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box27928_4_gram15_run box27928_4_gram15_left_eq box27928_4_gram15_right_eq box27928_4_gram16_checked box27928_4_gram19_checked

private def box27928_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram14_right.bind (run row27928Orientation.signs 1 0x6031))).map Grid.toRows)
private def box27928_4_gram20_run0 : Option (Grid 12) := box27928_4_gram20_run0Rows.map Grid.ofRows
private theorem box27928_4_gram20_run0_eq : (box27928_4_gram14_right.bind (run row27928Orientation.signs 1 0x6031)) = box27928_4_gram20_run0 := by decide +kernel

private theorem box27928_4_gram20_run : box27928_4_gram14_right.bind (run row27928Orientation.signs 1 0x6031) = box27928_4_gram20_run0 :=
  box27928_4_gram20_run0_eq

private def box27928_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram20_run0 0 0 1 9 (91174383340237) false).map Grid.toRows)
private def box27928_4_gram20_left : Option (Grid 12) := box27928_4_gram20_leftRows.map Grid.ofRows
private theorem box27928_4_gram20_left_eq : splitChild? row27928Orientation.signs box27928_4_gram20_run0 0 0 1 9 (91174383340237) false = box27928_4_gram20_left := by decide +kernel

private def box27928_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram20_run0 0 0 1 9 (91174383340237) true).map Grid.toRows)
private def box27928_4_gram20_right : Option (Grid 12) := box27928_4_gram20_rightRows.map Grid.ofRows
private theorem box27928_4_gram20_right_eq : splitChild? row27928Orientation.signs box27928_4_gram20_run0 0 0 1 9 (91174383340237) true = box27928_4_gram20_right := by decide +kernel

private def box27928_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram20_left.bind (run row27928Orientation.signs 22 0x4091852194a021905263a0628291329192612190a29660928691926121908193b083a2918091926190312190))).map Grid.toRows)
private def box27928_4_gram21_run0 : Option (Grid 12) := box27928_4_gram21_run0Rows.map Grid.ofRows
private theorem box27928_4_gram21_run0_eq : (box27928_4_gram20_left.bind (run row27928Orientation.signs 22 0x4091852194a021905263a0628291329192612190a29660928691926121908193b083a2918091926190312190)) = box27928_4_gram21_run0 := by decide +kernel

private theorem box27928_4_gram21_run : box27928_4_gram20_left.bind (run row27928Orientation.signs 22 0x4091852194a021905263a0628291329192612190a29660928691926121908193b083a2918091926190312190) = box27928_4_gram21_run0 :=
  box27928_4_gram21_run0_eq

private def box27928_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram21_run0 0 0 1 6 (70698306621151) false).map Grid.toRows)
private def box27928_4_gram21_left : Option (Grid 12) := box27928_4_gram21_leftRows.map Grid.ofRows
private theorem box27928_4_gram21_left_eq : splitChild? row27928Orientation.signs box27928_4_gram21_run0 0 0 1 6 (70698306621151) false = box27928_4_gram21_left := by decide +kernel

private def box27928_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram21_run0 0 0 1 6 (70698306621151) true).map Grid.toRows)
private def box27928_4_gram21_right : Option (Grid 12) := box27928_4_gram21_rightRows.map Grid.ofRows
private theorem box27928_4_gram21_right_eq : splitChild? row27928Orientation.signs box27928_4_gram21_run0 0 0 1 6 (70698306621151) true = box27928_4_gram21_right := by decide +kernel

private def box27928_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram21_left.bind (run row27928Orientation.signs 30 0x942042b7b28382913291b4902190b9403210b386b685b98385619261b051852194a02190b386b186b685a06286916391856192615261506160318621))).map Grid.toRows)
private def box27928_4_gram22_run0 : Option (Grid 12) := box27928_4_gram22_run0Rows.map Grid.ofRows
private theorem box27928_4_gram22_run0_eq : (box27928_4_gram21_left.bind (run row27928Orientation.signs 30 0x942042b7b28382913291b4902190b9403210b386b685b98385619261b051852194a02190b386b186b685a06286916391856192615261506160318621)) = box27928_4_gram22_run0 := by decide +kernel

private theorem box27928_4_gram22_run : box27928_4_gram21_left.bind (run row27928Orientation.signs 30 0x942042b7b28382913291b4902190b9403210b386b685b98385619261b051852194a02190b386b186b685a06286916391856192615261506160318621) = box27928_4_gram22_run0 :=
  box27928_4_gram22_run0_eq

def box27928_4_gram22 : Tree 12 := .close 30 0x942042b7b28382913291b4902190b9403210b386b685b98385619261b051852194a02190b386b186b685a06286916391856192615261506160318621
private theorem box27928_4_gram22_checked : box27928_4_gram22.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box27928_4_gram22_run (by decide +kernel)

private def box27928_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram21_right.bind (run row27928Orientation.signs 14 0x42b7b463649143914291b25194a0b386b186b6858691856152618621))).map Grid.toRows)
private def box27928_4_gram23_run0 : Option (Grid 12) := box27928_4_gram23_run0Rows.map Grid.ofRows
private theorem box27928_4_gram23_run0_eq : (box27928_4_gram21_right.bind (run row27928Orientation.signs 14 0x42b7b463649143914291b25194a0b386b186b6858691856152618621)) = box27928_4_gram23_run0 := by decide +kernel

private theorem box27928_4_gram23_run : box27928_4_gram21_right.bind (run row27928Orientation.signs 14 0x42b7b463649143914291b25194a0b386b186b6858691856152618621) = box27928_4_gram23_run0 :=
  box27928_4_gram23_run0_eq

def box27928_4_gram23 : Tree 12 := .close 14 0x42b7b463649143914291b25194a0b386b186b6858691856152618621
private theorem box27928_4_gram23_checked : box27928_4_gram23.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box27928_4_gram23_run (by decide +kernel)

def box27928_4_gram21 : Tree 12 := .split 22 0x4091852194a021905263a0628291329192612190a29660928691926121908193b083a2918091926190312190 1 6 (70698306621151) box27928_4_gram22 box27928_4_gram23
private theorem box27928_4_gram21_checked : box27928_4_gram21.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box27928_4_gram21_run box27928_4_gram21_left_eq box27928_4_gram21_right_eq box27928_4_gram22_checked box27928_4_gram23_checked

private def box27928_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram20_right.bind (run row27928Orientation.signs 32 0x91209210218771949174716481937192619294729132649182914291329197819761946192619741872194a02130321071a4819376a2a19261927182a7629162a06282913291409194619261826194a021303210a29661926092a0628691329192612190a2968193a291926190312190))).map Grid.toRows)
private def box27928_4_gram24_run0 : Option (Grid 12) := box27928_4_gram24_run0Rows.map Grid.ofRows
private theorem box27928_4_gram24_run0_eq : (box27928_4_gram20_right.bind (run row27928Orientation.signs 32 0x91209210218771949174716481937192619294729132649182914291329197819761946192619741872194a02130321071a4819376a2a19261927182a7629162a06282913291409194619261826194a021303210a29661926092a0628691329192612190a2968193a291926190312190)) = box27928_4_gram24_run0 := by decide +kernel

private def box27928_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram24_run0.bind (run row27928Orientation.signs 24 0x91209210218771949174716481937192619294729132649182914291329197819761946192619741872194a021303210))).map Grid.toRows)
private def box27928_4_gram24_run32 : Option (Grid 12) := box27928_4_gram24_run32Rows.map Grid.ofRows
private theorem box27928_4_gram24_run32_eq : (box27928_4_gram24_run0.bind (run row27928Orientation.signs 24 0x91209210218771949174716481937192619294729132649182914291329197819761946192619741872194a021303210)) = box27928_4_gram24_run32 := by decide +kernel

private theorem box27928_4_gram24_run : box27928_4_gram20_right.bind (run row27928Orientation.signs 56 0x91209210218771949174716481937192619294729132649182914291329197819761946192619741872194a02130321071a4819376a2a19261927182a7629162a06282913291409194619261826194a021303210a29661926092a0628691329192612190a2968193a291926190312190) = box27928_4_gram24_run32 :=
  run_from_eq row27928Orientation.signs 32 24 0x91209210218771949174716481937192619294729132649182914291329197819761946192619741872194a02130321071a4819376a2a19261927182a7629162a06282913291409194619261826194a021303210a29661926092a0628691329192612190a2968193a291926190312190 box27928_4_gram24_run0_eq (box27928_4_gram24_run32_eq)

def box27928_4_gram24 : Tree 12 := .close 56 0x91209210218771949174716481937192619294729132649182914291329197819761946192619741872194a02130321071a4819376a2a19261927182a7629162a06282913291409194619261826194a021303210a29661926092a0628691329192612190a2968193a291926190312190
private theorem box27928_4_gram24_checked : box27928_4_gram24.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box27928_4_gram24_run (by decide +kernel)

def box27928_4_gram20 : Tree 12 := .split 1 0x6031 1 9 (91174383340237) box27928_4_gram21 box27928_4_gram24
private theorem box27928_4_gram20_checked : box27928_4_gram20.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box27928_4_gram20_run box27928_4_gram20_left_eq box27928_4_gram20_right_eq box27928_4_gram21_checked box27928_4_gram24_checked

def box27928_4_gram14 : Tree 12 := .split 1 0x9031 1 6 (53100517723404) box27928_4_gram15 box27928_4_gram20
private theorem box27928_4_gram14_checked : box27928_4_gram14.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27928_4_gram14_run box27928_4_gram14_left_eq box27928_4_gram14_right_eq box27928_4_gram15_checked box27928_4_gram20_checked

def box27928_4_gram2 : Tree 12 := .split 0 0x0 1 9 (68282247473649) box27928_4_gram3 box27928_4_gram14
theorem box27928_4_gram2_checked : box27928_4_gram2.checkToFrom row27928Orientation.signs (fun _ => false) box27928_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27928_4_gram2_run box27928_4_gram2_left_eq box27928_4_gram2_right_eq box27928_4_gram3_checked box27928_4_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
