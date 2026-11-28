module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box05.Bounds

/-! # Gram checks for row 27928 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_5_gram3_run : box27928_5_gram2_left.bind (run row27928Orientation.signs 0 0x0) = box27928_5_gram2_left :=
  run_from_zero row27928Orientation.signs 0 box27928_5_gram2_left

private def box27928_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram2_left 0 0 1 6 (54131659971834) false).map Grid.toRows)
private def box27928_5_gram3_left : Option (Grid 12) := box27928_5_gram3_leftRows.map Grid.ofRows
private theorem box27928_5_gram3_left_eq : splitChild? row27928Orientation.signs box27928_5_gram2_left 0 0 1 6 (54131659971834) false = box27928_5_gram3_left := by decide +kernel

private def box27928_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram2_left 0 0 1 6 (54131659971834) true).map Grid.toRows)
private def box27928_5_gram3_right : Option (Grid 12) := box27928_5_gram3_rightRows.map Grid.ofRows
private theorem box27928_5_gram3_right_eq : splitChild? row27928Orientation.signs box27928_5_gram2_left 0 0 1 6 (54131659971834) true = box27928_5_gram3_right := by decide +kernel

private def box27928_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram3_left.bind (run row27928Orientation.signs 32 0xb398b986b186a186b983b65386919261506160312190b398b986b9838163b6539261219063b8b398b986b983b6538691b398b986b9838163b65363b8b398b986b9838691b398b98681638691))).map Grid.toRows)
private def box27928_5_gram4_run0 : Option (Grid 12) := box27928_5_gram4_run0Rows.map Grid.ofRows
private theorem box27928_5_gram4_run0_eq : (box27928_5_gram3_left.bind (run row27928Orientation.signs 32 0xb398b986b186a186b983b65386919261506160312190b398b986b9838163b6539261219063b8b398b986b983b6538691b398b986b9838163b65363b8b398b986b9838691b398b98681638691)) = box27928_5_gram4_run0 := by decide +kernel

private def box27928_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram4_run0.bind (run row27928Orientation.signs 6 0xb398b986b186a186b983b653))).map Grid.toRows)
private def box27928_5_gram4_run32 : Option (Grid 12) := box27928_5_gram4_run32Rows.map Grid.ofRows
private theorem box27928_5_gram4_run32_eq : (box27928_5_gram4_run0.bind (run row27928Orientation.signs 6 0xb398b986b186a186b983b653)) = box27928_5_gram4_run32 := by decide +kernel

private theorem box27928_5_gram4_run : box27928_5_gram3_left.bind (run row27928Orientation.signs 38 0xb398b986b186a186b983b65386919261506160312190b398b986b9838163b6539261219063b8b398b986b983b6538691b398b986b9838163b65363b8b398b986b9838691b398b98681638691) = box27928_5_gram4_run32 :=
  run_from_eq row27928Orientation.signs 32 6 0xb398b986b186a186b983b65386919261506160312190b398b986b9838163b6539261219063b8b398b986b983b6538691b398b986b9838163b65363b8b398b986b9838691b398b98681638691 box27928_5_gram4_run0_eq (box27928_5_gram4_run32_eq)

private def box27928_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram4_run32 0 0 1 9 (46320131791667) false).map Grid.toRows)
private def box27928_5_gram4_left : Option (Grid 12) := box27928_5_gram4_leftRows.map Grid.ofRows
private theorem box27928_5_gram4_left_eq : splitChild? row27928Orientation.signs box27928_5_gram4_run32 0 0 1 9 (46320131791667) false = box27928_5_gram4_left := by decide +kernel

private def box27928_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram4_run32 0 0 1 9 (46320131791667) true).map Grid.toRows)
private def box27928_5_gram4_right : Option (Grid 12) := box27928_5_gram4_rightRows.map Grid.ofRows
private theorem box27928_5_gram4_right_eq : splitChild? row27928Orientation.signs box27928_5_gram4_run32 0 0 1 9 (46320131791667) true = box27928_5_gram4_right := by decide +kernel

private def box27928_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram4_left.bind (run row27928Orientation.signs 5 0x916363b8b65386916391))).map Grid.toRows)
private def box27928_5_gram5_run0 : Option (Grid 12) := box27928_5_gram5_run0Rows.map Grid.ofRows
private theorem box27928_5_gram5_run0_eq : (box27928_5_gram4_left.bind (run row27928Orientation.signs 5 0x916363b8b65386916391)) = box27928_5_gram5_run0 := by decide +kernel

private theorem box27928_5_gram5_run : box27928_5_gram4_left.bind (run row27928Orientation.signs 5 0x916363b8b65386916391) = box27928_5_gram5_run0 :=
  box27928_5_gram5_run0_eq

def box27928_5_gram5 : Tree 12 := .close 5 0x916363b8b65386916391
private theorem box27928_5_gram5_checked : box27928_5_gram5.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box27928_5_gram5_run (by decide +kernel)

private def box27928_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram4_right.bind (run row27928Orientation.signs 31 0x942194a0219042b7b28390834291a0918091926182613261a031b4902190321063b8b398b986a1868193b983b083b65394a1869180919261b05190312190))).map Grid.toRows)
private def box27928_5_gram6_run0 : Option (Grid 12) := box27928_5_gram6_run0Rows.map Grid.ofRows
private theorem box27928_5_gram6_run0_eq : (box27928_5_gram4_right.bind (run row27928Orientation.signs 31 0x942194a0219042b7b28390834291a0918091926182613261a031b4902190321063b8b398b986a1868193b983b083b65394a1869180919261b05190312190)) = box27928_5_gram6_run0 := by decide +kernel

private theorem box27928_5_gram6_run : box27928_5_gram4_right.bind (run row27928Orientation.signs 31 0x942194a0219042b7b28390834291a0918091926182613261a031b4902190321063b8b398b986a1868193b983b083b65394a1869180919261b05190312190) = box27928_5_gram6_run0 :=
  box27928_5_gram6_run0_eq

def box27928_5_gram6 : Tree 12 := .close 31 0x942194a0219042b7b28390834291a0918091926182613261a031b4902190321063b8b398b986a1868193b983b083b65394a1869180919261b05190312190
private theorem box27928_5_gram6_checked : box27928_5_gram6.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box27928_5_gram6_run (by decide +kernel)

def box27928_5_gram4 : Tree 12 := .split 38 0xb398b986b186a186b983b65386919261506160312190b398b986b9838163b6539261219063b8b398b986b983b6538691b398b986b9838163b65363b8b398b986b9838691b398b98681638691 1 9 (46320131791667) box27928_5_gram5 box27928_5_gram6
private theorem box27928_5_gram4_checked : box27928_5_gram4.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box27928_5_gram4_run box27928_5_gram4_left_eq box27928_5_gram4_right_eq box27928_5_gram5_checked box27928_5_gram6_checked

private theorem box27928_5_gram7_run : box27928_5_gram3_right.bind (run row27928Orientation.signs 0 0x0) = box27928_5_gram3_right :=
  run_from_zero row27928Orientation.signs 0 box27928_5_gram3_right

private def box27928_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram3_right 0 0 1 9 (46320131791667) false).map Grid.toRows)
private def box27928_5_gram7_left : Option (Grid 12) := box27928_5_gram7_leftRows.map Grid.ofRows
private theorem box27928_5_gram7_left_eq : splitChild? row27928Orientation.signs box27928_5_gram3_right 0 0 1 9 (46320131791667) false = box27928_5_gram7_left := by decide +kernel

private def box27928_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram3_right 0 0 1 9 (46320131791667) true).map Grid.toRows)
private def box27928_5_gram7_right : Option (Grid 12) := box27928_5_gram7_rightRows.map Grid.ofRows
private theorem box27928_5_gram7_right_eq : splitChild? row27928Orientation.signs box27928_5_gram3_right 0 0 1 9 (46320131791667) true = box27928_5_gram7_right := by decide +kernel

private def box27928_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram7_left.bind (run row27928Orientation.signs 32 0xb398b986b9839083b653a09180913210b398b986b983b6532190b398b986b983b653b398b986b983b653b398b986b98394a18691a031b398a196b986a38681938691))).map Grid.toRows)
private def box27928_5_gram8_run0 : Option (Grid 12) := box27928_5_gram8_run0Rows.map Grid.ofRows
private theorem box27928_5_gram8_run0_eq : (box27928_5_gram7_left.bind (run row27928Orientation.signs 32 0xb398b986b9839083b653a09180913210b398b986b983b6532190b398b986b983b653b398b986b983b653b398b986b98394a18691a031b398a196b986a38681938691)) = box27928_5_gram8_run0 := by decide +kernel

private def box27928_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram8_run0.bind (run row27928Orientation.signs 1 0xb398))).map Grid.toRows)
private def box27928_5_gram8_run32 : Option (Grid 12) := box27928_5_gram8_run32Rows.map Grid.ofRows
private theorem box27928_5_gram8_run32_eq : (box27928_5_gram8_run0.bind (run row27928Orientation.signs 1 0xb398)) = box27928_5_gram8_run32 := by decide +kernel

private theorem box27928_5_gram8_run : box27928_5_gram7_left.bind (run row27928Orientation.signs 33 0xb398b986b9839083b653a09180913210b398b986b983b6532190b398b986b983b653b398b986b983b653b398b986b98394a18691a031b398a196b986a38681938691) = box27928_5_gram8_run32 :=
  run_from_eq row27928Orientation.signs 32 1 0xb398b986b9839083b653a09180913210b398b986b983b6532190b398b986b983b653b398b986b983b653b398b986b98394a18691a031b398a196b986a38681938691 box27928_5_gram8_run0_eq (box27928_5_gram8_run32_eq)

private def box27928_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram8_run32 0 0 1 6 (71705712838908) false).map Grid.toRows)
private def box27928_5_gram8_left : Option (Grid 12) := box27928_5_gram8_leftRows.map Grid.ofRows
private theorem box27928_5_gram8_left_eq : splitChild? row27928Orientation.signs box27928_5_gram8_run32 0 0 1 6 (71705712838908) false = box27928_5_gram8_left := by decide +kernel

private def box27928_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram8_run32 0 0 1 6 (71705712838908) true).map Grid.toRows)
private def box27928_5_gram8_right : Option (Grid 12) := box27928_5_gram8_rightRows.map Grid.ofRows
private theorem box27928_5_gram8_right_eq : splitChild? row27928Orientation.signs box27928_5_gram8_run32 0 0 1 6 (71705712838908) true = box27928_5_gram8_right := by decide +kernel

private def box27928_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram8_left.bind (run row27928Orientation.signs 32 0xb094b9839083b472429180914091b251b0518031b290b39842b7b196b986b983b2838163b65394a18291526132615061b0516031b490219063b8b398b196a196b986b983b083b653b05386916391809192615061603194a0))).map Grid.toRows)
private def box27928_5_gram9_run0 : Option (Grid 12) := box27928_5_gram9_run0Rows.map Grid.ofRows
private theorem box27928_5_gram9_run0_eq : (box27928_5_gram8_left.bind (run row27928Orientation.signs 32 0xb094b9839083b472429180914091b251b0518031b290b39842b7b196b986b983b2838163b65394a18291526132615061b0516031b490219063b8b398b196a196b986b983b083b653b05386916391809192615061603194a0)) = box27928_5_gram9_run0 := by decide +kernel

private def box27928_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram9_run0.bind (run row27928Orientation.signs 12 0xb094b9839083b472429180914091b251b0518031b290b398))).map Grid.toRows)
private def box27928_5_gram9_run32 : Option (Grid 12) := box27928_5_gram9_run32Rows.map Grid.ofRows
private theorem box27928_5_gram9_run32_eq : (box27928_5_gram9_run0.bind (run row27928Orientation.signs 12 0xb094b9839083b472429180914091b251b0518031b290b398)) = box27928_5_gram9_run32 := by decide +kernel

private theorem box27928_5_gram9_run : box27928_5_gram8_left.bind (run row27928Orientation.signs 44 0xb094b9839083b472429180914091b251b0518031b290b39842b7b196b986b983b2838163b65394a18291526132615061b0516031b490219063b8b398b196a196b986b983b083b653b05386916391809192615061603194a0) = box27928_5_gram9_run32 :=
  run_from_eq row27928Orientation.signs 32 12 0xb094b9839083b472429180914091b251b0518031b290b39842b7b196b986b983b2838163b65394a18291526132615061b0516031b490219063b8b398b196a196b986b983b083b653b05386916391809192615061603194a0 box27928_5_gram9_run0_eq (box27928_5_gram9_run32_eq)

def box27928_5_gram9 : Tree 12 := .close 44 0xb094b9839083b472429180914091b251b0518031b290b39842b7b196b986b983b2838163b65394a18291526132615061b0516031b490219063b8b398b196a196b986b983b083b653b05386916391809192615061603194a0
private theorem box27928_5_gram9_checked : box27928_5_gram9.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box27928_5_gram9_run (by decide +kernel)

private def box27928_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram8_right.bind (run row27928Orientation.signs 32 0x942121309420321032b842b72194b274b253b49232b842b7b274b253b472b49032b8b39842b7b986b274b983b653b253b472b051b490b39842b7b986b186b274b983b653b2535361b051b49063b8b39842b7b986b186b983b653b253429140915361b051b49063a9b398b986b186b983b65394a1a39153615061b051603163b8b398a196b986b186b983b08386918291526150616031))).map Grid.toRows)
private def box27928_5_gram10_run0 : Option (Grid 12) := box27928_5_gram10_run0Rows.map Grid.ofRows
private theorem box27928_5_gram10_run0_eq : (box27928_5_gram8_right.bind (run row27928Orientation.signs 32 0x942121309420321032b842b72194b274b253b49232b842b7b274b253b472b49032b8b39842b7b986b274b983b653b253b472b051b490b39842b7b986b186b274b983b653b2535361b051b49063b8b39842b7b986b186b983b653b253429140915361b051b49063a9b398b986b186b983b65394a1a39153615061b051603163b8b398a196b986b186b983b08386918291526150616031)) = box27928_5_gram10_run0 := by decide +kernel

private def box27928_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram10_run0.bind (run row27928Orientation.signs 32 0x942121309420321032b842b72194b274b253b49232b842b7b274b253b472b49032b8b39842b7b986b274b983b653b253b472b051b490b39842b7b986b186b274b983b653b2535361b051b49063b8b39842b7b986b186))).map Grid.toRows)
private def box27928_5_gram10_run32 : Option (Grid 12) := box27928_5_gram10_run32Rows.map Grid.ofRows
private theorem box27928_5_gram10_run32_eq : (box27928_5_gram10_run0.bind (run row27928Orientation.signs 32 0x942121309420321032b842b72194b274b253b49232b842b7b274b253b472b49032b8b39842b7b986b274b983b653b253b472b051b490b39842b7b986b186b274b983b653b2535361b051b49063b8b39842b7b986b186)) = box27928_5_gram10_run32 := by decide +kernel

private def box27928_5_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram10_run32.bind (run row27928Orientation.signs 11 0x942121309420321032b842b72194b274b253b49232b8))).map Grid.toRows)
private def box27928_5_gram10_run64 : Option (Grid 12) := box27928_5_gram10_run64Rows.map Grid.ofRows
private theorem box27928_5_gram10_run64_eq : (box27928_5_gram10_run32.bind (run row27928Orientation.signs 11 0x942121309420321032b842b72194b274b253b49232b8)) = box27928_5_gram10_run64 := by decide +kernel

private theorem box27928_5_gram10_run : box27928_5_gram8_right.bind (run row27928Orientation.signs 75 0x942121309420321032b842b72194b274b253b49232b842b7b274b253b472b49032b8b39842b7b986b274b983b653b253b472b051b490b39842b7b986b186b274b983b653b2535361b051b49063b8b39842b7b986b186b983b653b253429140915361b051b49063a9b398b986b186b983b65394a1a39153615061b051603163b8b398a196b986b186b983b08386918291526150616031) = box27928_5_gram10_run64 :=
  run_from_eq row27928Orientation.signs 32 43 0x942121309420321032b842b72194b274b253b49232b842b7b274b253b472b49032b8b39842b7b986b274b983b653b253b472b051b490b39842b7b986b186b274b983b653b2535361b051b49063b8b39842b7b986b186b983b653b253429140915361b051b49063a9b398b986b186b983b65394a1a39153615061b051603163b8b398a196b986b186b983b08386918291526150616031 box27928_5_gram10_run0_eq (run_from_eq row27928Orientation.signs 32 11 0x942121309420321032b842b72194b274b253b49232b842b7b274b253b472b49032b8b39842b7b986b274b983b653b253b472b051b490b39842b7b986b186b274b983b653b2535361b051b49063b8b39842b7b986b186 box27928_5_gram10_run32_eq (box27928_5_gram10_run64_eq))

def box27928_5_gram10 : Tree 12 := .close 75 0x942121309420321032b842b72194b274b253b49232b842b7b274b253b472b49032b8b39842b7b986b274b983b653b253b472b051b490b39842b7b986b186b274b983b653b2535361b051b49063b8b39842b7b986b186b983b653b253429140915361b051b49063a9b398b986b186b983b65394a1a39153615061b051603163b8b398a196b986b186b983b08386918291526150616031
private theorem box27928_5_gram10_checked : box27928_5_gram10.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box27928_5_gram10_run (by decide +kernel)

def box27928_5_gram8 : Tree 12 := .split 33 0xb398b986b9839083b653a09180913210b398b986b983b6532190b398b986b983b653b398b986b983b653b398b986b98394a18691a031b398a196b986a38681938691 1 6 (71705712838908) box27928_5_gram9 box27928_5_gram10
private theorem box27928_5_gram8_checked : box27928_5_gram8.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box27928_5_gram8_run box27928_5_gram8_left_eq box27928_5_gram8_right_eq box27928_5_gram9_checked box27928_5_gram10_checked

private def box27928_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram7_right.bind (run row27928Orientation.signs 32 0x9083a0628091409194a0a29690835263329180914091926194a0219090838091409194a0849390834391a0918091409194a0a062a296b0839083608394a18691a2918091926195212190a19681936091526190312190))).map Grid.toRows)
private def box27928_5_gram11_run0 : Option (Grid 12) := box27928_5_gram11_run0Rows.map Grid.ofRows
private theorem box27928_5_gram11_run0_eq : (box27928_5_gram7_right.bind (run row27928Orientation.signs 32 0x9083a0628091409194a0a29690835263329180914091926194a0219090838091409194a0849390834391a0918091409194a0a062a296b0839083608394a18691a2918091926195212190a19681936091526190312190)) = box27928_5_gram11_run0 := by decide +kernel

private def box27928_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram11_run0.bind (run row27928Orientation.signs 11 0x9083a0628091409194a0a29690835263329180914091))).map Grid.toRows)
private def box27928_5_gram11_run32 : Option (Grid 12) := box27928_5_gram11_run32Rows.map Grid.ofRows
private theorem box27928_5_gram11_run32_eq : (box27928_5_gram11_run0.bind (run row27928Orientation.signs 11 0x9083a0628091409194a0a29690835263329180914091)) = box27928_5_gram11_run32 := by decide +kernel

private theorem box27928_5_gram11_run : box27928_5_gram7_right.bind (run row27928Orientation.signs 43 0x9083a0628091409194a0a29690835263329180914091926194a0219090838091409194a0849390834391a0918091409194a0a062a296b0839083608394a18691a2918091926195212190a19681936091526190312190) = box27928_5_gram11_run32 :=
  run_from_eq row27928Orientation.signs 32 11 0x9083a0628091409194a0a29690835263329180914091926194a0219090838091409194a0849390834391a0918091409194a0a062a296b0839083608394a18691a2918091926195212190a19681936091526190312190 box27928_5_gram11_run0_eq (box27928_5_gram11_run32_eq)

private def box27928_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram11_run32 0 0 1 6 (71705712838908) false).map Grid.toRows)
private def box27928_5_gram11_left : Option (Grid 12) := box27928_5_gram11_leftRows.map Grid.ofRows
private theorem box27928_5_gram11_left_eq : splitChild? row27928Orientation.signs box27928_5_gram11_run32 0 0 1 6 (71705712838908) false = box27928_5_gram11_left := by decide +kernel

private def box27928_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_5_gram11_run32 0 0 1 6 (71705712838908) true).map Grid.toRows)
private def box27928_5_gram11_right : Option (Grid 12) := box27928_5_gram11_rightRows.map Grid.ofRows
private theorem box27928_5_gram11_right_eq : splitChild? row27928Orientation.signs box27928_5_gram11_run32 0 0 1 6 (71705712838908) true = box27928_5_gram11_right := by decide +kernel

private def box27928_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram11_left.bind (run row27928Orientation.signs 32 0x8274876464928472764284916491829142919240942042b7b283b490b398b983829142914091b05194a03210b398b986b186b695b983a091409194a0b398a196b986b685a06286919561856150616031))).map Grid.toRows)
private def box27928_5_gram12_run0 : Option (Grid 12) := box27928_5_gram12_run0Rows.map Grid.ofRows
private theorem box27928_5_gram12_run0_eq : (box27928_5_gram11_left.bind (run row27928Orientation.signs 32 0x8274876464928472764284916491829142919240942042b7b283b490b398b983829142914091b05194a03210b398b986b186b695b983a091409194a0b398a196b986b685a06286919561856150616031)) = box27928_5_gram12_run0 := by decide +kernel

private def box27928_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram12_run0.bind (run row27928Orientation.signs 8 0x82748764649284727642849164918291))).map Grid.toRows)
private def box27928_5_gram12_run32 : Option (Grid 12) := box27928_5_gram12_run32Rows.map Grid.ofRows
private theorem box27928_5_gram12_run32_eq : (box27928_5_gram12_run0.bind (run row27928Orientation.signs 8 0x82748764649284727642849164918291)) = box27928_5_gram12_run32 := by decide +kernel

private theorem box27928_5_gram12_run : box27928_5_gram11_left.bind (run row27928Orientation.signs 40 0x8274876464928472764284916491829142919240942042b7b283b490b398b983829142914091b05194a03210b398b986b186b695b983a091409194a0b398a196b986b685a06286919561856150616031) = box27928_5_gram12_run32 :=
  run_from_eq row27928Orientation.signs 32 8 0x8274876464928472764284916491829142919240942042b7b283b490b398b983829142914091b05194a03210b398b986b186b695b983a091409194a0b398a196b986b685a06286919561856150616031 box27928_5_gram12_run0_eq (box27928_5_gram12_run32_eq)

def box27928_5_gram12 : Tree 12 := .close 40 0x8274876464928472764284916491829142919240942042b7b283b490b398b983829142914091b05194a03210b398b986b186b695b983a091409194a0b398a196b986b685a06286919561856150616031
private theorem box27928_5_gram12_checked : box27928_5_gram12.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box27928_5_gram12_run (by decide +kernel)

private def box27928_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram11_right.bind (run row27928Orientation.signs 32 0x61b8b19886b5b695b965b165b684b47284914291948194a064a884b742b7b274b472874284914291409194a0b49084b742b7b2748764b082b47276424291409194a0b49084b742b7b2748764b082b4728472873284914291409194a0b49042b7b2747364b983b283a062764264914391429140917361b051734194a0b490714042b7a296b386b186b685b983b2837182329140913261b051852194a0b4902190b386b186b685b9837082a062829140919261b051852194a02190951063a9a296b386b186b6855263a062a3914391829132914091856192615061852194a02190a296a196a386a06286916391829180916091409195619261603194a02190))).map Grid.toRows)
private def box27928_5_gram13_run0 : Option (Grid 12) := box27928_5_gram13_run0Rows.map Grid.ofRows
private theorem box27928_5_gram13_run0_eq : (box27928_5_gram11_right.bind (run row27928Orientation.signs 32 0x61b8b19886b5b695b965b165b684b47284914291948194a064a884b742b7b274b472874284914291409194a0b49084b742b7b2748764b082b47276424291409194a0b49084b742b7b2748764b082b4728472873284914291409194a0b49042b7b2747364b983b283a062764264914391429140917361b051734194a0b490714042b7a296b386b186b685b983b2837182329140913261b051852194a0b4902190b386b186b685b9837082a062829140919261b051852194a02190951063a9a296b386b186b6855263a062a3914391829132914091856192615061852194a02190a296a196a386a06286916391829180916091409195619261603194a02190)) = box27928_5_gram13_run0 := by decide +kernel

private def box27928_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram13_run0.bind (run row27928Orientation.signs 32 0x61b8b19886b5b695b965b165b684b47284914291948194a064a884b742b7b274b472874284914291409194a0b49084b742b7b2748764b082b47276424291409194a0b49084b742b7b2748764b082b4728472873284914291409194a0b49042b7b2747364b983b283a062764264914391429140917361b051734194a0b490714042b7a296b386b186b685b983b2837182329140913261b051852194a0b4902190b386b186b685b9837082a062829140919261b051852194a02190951063a9))).map Grid.toRows)
private def box27928_5_gram13_run32 : Option (Grid 12) := box27928_5_gram13_run32Rows.map Grid.ofRows
private theorem box27928_5_gram13_run32_eq : (box27928_5_gram13_run0.bind (run row27928Orientation.signs 32 0x61b8b19886b5b695b965b165b684b47284914291948194a064a884b742b7b274b472874284914291409194a0b49084b742b7b2748764b082b47276424291409194a0b49084b742b7b2748764b082b4728472873284914291409194a0b49042b7b2747364b983b283a062764264914391429140917361b051734194a0b490714042b7a296b386b186b685b983b2837182329140913261b051852194a0b4902190b386b186b685b9837082a062829140919261b051852194a02190951063a9)) = box27928_5_gram13_run32 := by decide +kernel

private def box27928_5_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram13_run32.bind (run row27928Orientation.signs 32 0x61b8b19886b5b695b965b165b684b47284914291948194a064a884b742b7b274b472874284914291409194a0b49084b742b7b2748764b082b47276424291409194a0b49084b742b7b2748764b082b4728472873284914291409194a0b49042b7b2747364b983b283a062764264914391429140917361b051734194a0b490))).map Grid.toRows)
private def box27928_5_gram13_run64 : Option (Grid 12) := box27928_5_gram13_run64Rows.map Grid.ofRows
private theorem box27928_5_gram13_run64_eq : (box27928_5_gram13_run32.bind (run row27928Orientation.signs 32 0x61b8b19886b5b695b965b165b684b47284914291948194a064a884b742b7b274b472874284914291409194a0b49084b742b7b2748764b082b47276424291409194a0b49084b742b7b2748764b082b4728472873284914291409194a0b49042b7b2747364b983b283a062764264914391429140917361b051734194a0b490)) = box27928_5_gram13_run64 := by decide +kernel

private def box27928_5_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_5_gram13_run64.bind (run row27928Orientation.signs 31 0x61b8b19886b5b695b965b165b684b47284914291948194a064a884b742b7b274b472874284914291409194a0b49084b742b7b2748764b082b47276424291))).map Grid.toRows)
private def box27928_5_gram13_run96 : Option (Grid 12) := box27928_5_gram13_run96Rows.map Grid.ofRows
private theorem box27928_5_gram13_run96_eq : (box27928_5_gram13_run64.bind (run row27928Orientation.signs 31 0x61b8b19886b5b695b965b165b684b47284914291948194a064a884b742b7b274b472874284914291409194a0b49084b742b7b2748764b082b47276424291)) = box27928_5_gram13_run96 := by decide +kernel

private theorem box27928_5_gram13_run : box27928_5_gram11_right.bind (run row27928Orientation.signs 127 0x61b8b19886b5b695b965b165b684b47284914291948194a064a884b742b7b274b472874284914291409194a0b49084b742b7b2748764b082b47276424291409194a0b49084b742b7b2748764b082b4728472873284914291409194a0b49042b7b2747364b983b283a062764264914391429140917361b051734194a0b490714042b7a296b386b186b685b983b2837182329140913261b051852194a0b4902190b386b186b685b9837082a062829140919261b051852194a02190951063a9a296b386b186b6855263a062a3914391829132914091856192615061852194a02190a296a196a386a06286916391829180916091409195619261603194a02190) = box27928_5_gram13_run96 :=
  run_from_eq row27928Orientation.signs 32 95 0x61b8b19886b5b695b965b165b684b47284914291948194a064a884b742b7b274b472874284914291409194a0b49084b742b7b2748764b082b47276424291409194a0b49084b742b7b2748764b082b4728472873284914291409194a0b49042b7b2747364b983b283a062764264914391429140917361b051734194a0b490714042b7a296b386b186b685b983b2837182329140913261b051852194a0b4902190b386b186b685b9837082a062829140919261b051852194a02190951063a9a296b386b186b6855263a062a3914391829132914091856192615061852194a02190a296a196a386a06286916391829180916091409195619261603194a02190 box27928_5_gram13_run0_eq (run_from_eq row27928Orientation.signs 32 63 0x61b8b19886b5b695b965b165b684b47284914291948194a064a884b742b7b274b472874284914291409194a0b49084b742b7b2748764b082b47276424291409194a0b49084b742b7b2748764b082b4728472873284914291409194a0b49042b7b2747364b983b283a062764264914391429140917361b051734194a0b490714042b7a296b386b186b685b983b2837182329140913261b051852194a0b4902190b386b186b685b9837082a062829140919261b051852194a02190951063a9 box27928_5_gram13_run32_eq (run_from_eq row27928Orientation.signs 32 31 0x61b8b19886b5b695b965b165b684b47284914291948194a064a884b742b7b274b472874284914291409194a0b49084b742b7b2748764b082b47276424291409194a0b49084b742b7b2748764b082b4728472873284914291409194a0b49042b7b2747364b983b283a062764264914391429140917361b051734194a0b490 box27928_5_gram13_run64_eq (box27928_5_gram13_run96_eq)))

def box27928_5_gram13 : Tree 12 := .close 127 0x61b8b19886b5b695b965b165b684b47284914291948194a064a884b742b7b274b472874284914291409194a0b49084b742b7b2748764b082b47276424291409194a0b49084b742b7b2748764b082b4728472873284914291409194a0b49042b7b2747364b983b283a062764264914391429140917361b051734194a0b490714042b7a296b386b186b685b983b2837182329140913261b051852194a0b4902190b386b186b685b9837082a062829140919261b051852194a02190951063a9a296b386b186b6855263a062a3914391829132914091856192615061852194a02190a296a196a386a06286916391829180916091409195619261603194a02190
private theorem box27928_5_gram13_checked : box27928_5_gram13.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box27928_5_gram13_run (by decide +kernel)

def box27928_5_gram11 : Tree 12 := .split 43 0x9083a0628091409194a0a29690835263329180914091926194a0219090838091409194a0849390834391a0918091409194a0a062a296b0839083608394a18691a2918091926195212190a19681936091526190312190 1 6 (71705712838908) box27928_5_gram12 box27928_5_gram13
private theorem box27928_5_gram11_checked : box27928_5_gram11.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box27928_5_gram11_run box27928_5_gram11_left_eq box27928_5_gram11_right_eq box27928_5_gram12_checked box27928_5_gram13_checked

def box27928_5_gram7 : Tree 12 := .split 0 0x0 1 9 (46320131791667) box27928_5_gram8 box27928_5_gram11
private theorem box27928_5_gram7_checked : box27928_5_gram7.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box27928_5_gram7_run box27928_5_gram7_left_eq box27928_5_gram7_right_eq box27928_5_gram8_checked box27928_5_gram11_checked

def box27928_5_gram3 : Tree 12 := .split 0 0x0 1 6 (54131659971834) box27928_5_gram4 box27928_5_gram7
theorem box27928_5_gram3_checked : box27928_5_gram3.checkToFrom row27928Orientation.signs (fun _ => false) box27928_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box27928_5_gram3_run box27928_5_gram3_left_eq box27928_5_gram3_right_eq box27928_5_gram4_checked box27928_5_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
