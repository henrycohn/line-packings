module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box10.Bounds

/-! # Gram checks for row 27928 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_10_gram3_run : box27928_10_gram2_left.bind (run row27928Orientation.signs 0 0x0) = box27928_10_gram2_left :=
  run_from_zero row27928Orientation.signs 0 box27928_10_gram2_left

private def box27928_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram2_left 0 0 1 6 (59208413361296) false).map Grid.toRows)
private def box27928_10_gram3_left : Option (Grid 12) := box27928_10_gram3_leftRows.map Grid.ofRows
private theorem box27928_10_gram3_left_eq : splitChild? row27928Orientation.signs box27928_10_gram2_left 0 0 1 6 (59208413361296) false = box27928_10_gram3_left := by decide +kernel

private def box27928_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram2_left 0 0 1 6 (59208413361296) true).map Grid.toRows)
private def box27928_10_gram3_right : Option (Grid 12) := box27928_10_gram3_rightRows.map Grid.ofRows
private theorem box27928_10_gram3_right_eq : splitChild? row27928Orientation.signs box27928_10_gram2_left 0 0 1 6 (59208413361296) true = box27928_10_gram3_right := by decide +kernel

private def box27928_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram3_left.bind (run row27928Orientation.signs 26 0xb698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b698b983b398b9868691))).map Grid.toRows)
private def box27928_10_gram4_run0 : Option (Grid 12) := box27928_10_gram4_run0Rows.map Grid.ofRows
private theorem box27928_10_gram4_run0_eq : (box27928_10_gram3_left.bind (run row27928Orientation.signs 26 0xb698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b698b983b398b9868691)) = box27928_10_gram4_run0 := by decide +kernel

private theorem box27928_10_gram4_run : box27928_10_gram3_left.bind (run row27928Orientation.signs 26 0xb698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b698b983b398b9868691) = box27928_10_gram4_run0 :=
  box27928_10_gram4_run0_eq

private def box27928_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram4_run0 0 0 1 9 (50353556073073) false).map Grid.toRows)
private def box27928_10_gram4_left : Option (Grid 12) := box27928_10_gram4_leftRows.map Grid.ofRows
private theorem box27928_10_gram4_left_eq : splitChild? row27928Orientation.signs box27928_10_gram4_run0 0 0 1 9 (50353556073073) false = box27928_10_gram4_left := by decide +kernel

private def box27928_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram4_run0 0 0 1 9 (50353556073073) true).map Grid.toRows)
private def box27928_10_gram4_right : Option (Grid 12) := box27928_10_gram4_rightRows.map Grid.ofRows
private theorem box27928_10_gram4_right_eq : splitChild? row27928Orientation.signs box27928_10_gram4_run0 0 0 1 9 (50353556073073) true = box27928_10_gram4_right := by decide +kernel

private def box27928_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram4_left.bind (run row27928Orientation.signs 3 0x619363b88691))).map Grid.toRows)
private def box27928_10_gram5_run0 : Option (Grid 12) := box27928_10_gram5_run0Rows.map Grid.ofRows
private theorem box27928_10_gram5_run0_eq : (box27928_10_gram4_left.bind (run row27928Orientation.signs 3 0x619363b88691)) = box27928_10_gram5_run0 := by decide +kernel

private theorem box27928_10_gram5_run : box27928_10_gram4_left.bind (run row27928Orientation.signs 3 0x619363b88691) = box27928_10_gram5_run0 :=
  box27928_10_gram5_run0_eq

def box27928_10_gram5 : Tree 12 := .close 3 0x619363b88691
private theorem box27928_10_gram5_checked : box27928_10_gram5.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27928_10_gram5_run (by decide +kernel)

private def box27928_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram4_right.bind (run row27928Orientation.signs 32 0x942042b79083b47242918091409194a0b490b290219042b7b986b274b983b2839083b0924291a09180914091926194a0b4902190b698b39842b7b986b274b983b28390834291a0918091409192618261b05194a0b4902190b698b39842b7b986b186b983b2834091b05194a0b4903210b698b398b986b186b9839083a09180914091b05194a02190b698b398b986b186b9839083a09180914091926182613261506194a02190b698b398b986b98390836083a091809163b8b698b398b986a086b983b0839083608394a1869180919261219063b8b698b398a196b9868193b98386919031))).map Grid.toRows)
private def box27928_10_gram6_run0 : Option (Grid 12) := box27928_10_gram6_run0Rows.map Grid.ofRows
private theorem box27928_10_gram6_run0_eq : (box27928_10_gram4_right.bind (run row27928Orientation.signs 32 0x942042b79083b47242918091409194a0b490b290219042b7b986b274b983b2839083b0924291a09180914091926194a0b4902190b698b39842b7b986b274b983b28390834291a0918091409192618261b05194a0b4902190b698b39842b7b986b186b983b2834091b05194a0b4903210b698b398b986b186b9839083a09180914091b05194a02190b698b398b986b186b9839083a09180914091926182613261506194a02190b698b398b986b98390836083a091809163b8b698b398b986a086b983b0839083608394a1869180919261219063b8b698b398a196b9868193b98386919031)) = box27928_10_gram6_run0 := by decide +kernel

private def box27928_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram6_run0.bind (run row27928Orientation.signs 32 0x942042b79083b47242918091409194a0b490b290219042b7b986b274b983b2839083b0924291a09180914091926194a0b4902190b698b39842b7b986b274b983b28390834291a0918091409192618261b05194a0b4902190b698b39842b7b986b186b983b2834091b05194a0b4903210b698b398b986b186b9839083a09180914091b05194a02190b698b398b986b186b9839083a09180914091926182613261506194a0))).map Grid.toRows)
private def box27928_10_gram6_run32 : Option (Grid 12) := box27928_10_gram6_run32Rows.map Grid.ofRows
private theorem box27928_10_gram6_run32_eq : (box27928_10_gram6_run0.bind (run row27928Orientation.signs 32 0x942042b79083b47242918091409194a0b490b290219042b7b986b274b983b2839083b0924291a09180914091926194a0b4902190b698b39842b7b986b274b983b28390834291a0918091409192618261b05194a0b4902190b698b39842b7b986b186b983b2834091b05194a0b4903210b698b398b986b186b9839083a09180914091b05194a02190b698b398b986b186b9839083a09180914091926182613261506194a0)) = box27928_10_gram6_run32 := by decide +kernel

private def box27928_10_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram6_run32.bind (run row27928Orientation.signs 32 0x942042b79083b47242918091409194a0b490b290219042b7b986b274b983b2839083b0924291a09180914091926194a0b4902190b698b39842b7b986b274b983b28390834291a0918091409192618261b05194a0b4902190b698b39842b7b986b186b983))).map Grid.toRows)
private def box27928_10_gram6_run64 : Option (Grid 12) := box27928_10_gram6_run64Rows.map Grid.ofRows
private theorem box27928_10_gram6_run64_eq : (box27928_10_gram6_run32.bind (run row27928Orientation.signs 32 0x942042b79083b47242918091409194a0b490b290219042b7b986b274b983b2839083b0924291a09180914091926194a0b4902190b698b39842b7b986b274b983b28390834291a0918091409192618261b05194a0b4902190b698b39842b7b986b186b983)) = box27928_10_gram6_run64 := by decide +kernel

private def box27928_10_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram6_run64.bind (run row27928Orientation.signs 18 0x942042b79083b47242918091409194a0b490b290219042b7b986b274b983b2839083b092))).map Grid.toRows)
private def box27928_10_gram6_run96 : Option (Grid 12) := box27928_10_gram6_run96Rows.map Grid.ofRows
private theorem box27928_10_gram6_run96_eq : (box27928_10_gram6_run64.bind (run row27928Orientation.signs 18 0x942042b79083b47242918091409194a0b490b290219042b7b986b274b983b2839083b092)) = box27928_10_gram6_run96 := by decide +kernel

private theorem box27928_10_gram6_run : box27928_10_gram4_right.bind (run row27928Orientation.signs 114 0x942042b79083b47242918091409194a0b490b290219042b7b986b274b983b2839083b0924291a09180914091926194a0b4902190b698b39842b7b986b274b983b28390834291a0918091409192618261b05194a0b4902190b698b39842b7b986b186b983b2834091b05194a0b4903210b698b398b986b186b9839083a09180914091b05194a02190b698b398b986b186b9839083a09180914091926182613261506194a02190b698b398b986b98390836083a091809163b8b698b398b986a086b983b0839083608394a1869180919261219063b8b698b398a196b9868193b98386919031) = box27928_10_gram6_run96 :=
  run_from_eq row27928Orientation.signs 32 82 0x942042b79083b47242918091409194a0b490b290219042b7b986b274b983b2839083b0924291a09180914091926194a0b4902190b698b39842b7b986b274b983b28390834291a0918091409192618261b05194a0b4902190b698b39842b7b986b186b983b2834091b05194a0b4903210b698b398b986b186b9839083a09180914091b05194a02190b698b398b986b186b9839083a09180914091926182613261506194a02190b698b398b986b98390836083a091809163b8b698b398b986a086b983b0839083608394a1869180919261219063b8b698b398a196b9868193b98386919031 box27928_10_gram6_run0_eq (run_from_eq row27928Orientation.signs 32 50 0x942042b79083b47242918091409194a0b490b290219042b7b986b274b983b2839083b0924291a09180914091926194a0b4902190b698b39842b7b986b274b983b28390834291a0918091409192618261b05194a0b4902190b698b39842b7b986b186b983b2834091b05194a0b4903210b698b398b986b186b9839083a09180914091b05194a02190b698b398b986b186b9839083a09180914091926182613261506194a0 box27928_10_gram6_run32_eq (run_from_eq row27928Orientation.signs 32 18 0x942042b79083b47242918091409194a0b490b290219042b7b986b274b983b2839083b0924291a09180914091926194a0b4902190b698b39842b7b986b274b983b28390834291a0918091409192618261b05194a0b4902190b698b39842b7b986b186b983 box27928_10_gram6_run64_eq (box27928_10_gram6_run96_eq)))

def box27928_10_gram6 : Tree 12 := .close 114 0x942042b79083b47242918091409194a0b490b290219042b7b986b274b983b2839083b0924291a09180914091926194a0b4902190b698b39842b7b986b274b983b28390834291a0918091409192618261b05194a0b4902190b698b39842b7b986b186b983b2834091b05194a0b4903210b698b398b986b186b9839083a09180914091b05194a02190b698b398b986b186b9839083a09180914091926182613261506194a02190b698b398b986b98390836083a091809163b8b698b398b986a086b983b0839083608394a1869180919261219063b8b698b398a196b9868193b98386919031
private theorem box27928_10_gram6_checked : box27928_10_gram6.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram6_run (by decide +kernel)

def box27928_10_gram4 : Tree 12 := .split 26 0xb698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b698b983b398b9868691 1 9 (50353556073073) box27928_10_gram5 box27928_10_gram6
private theorem box27928_10_gram4_checked : box27928_10_gram4.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box27928_10_gram4_run box27928_10_gram4_left_eq box27928_10_gram4_right_eq box27928_10_gram5_checked box27928_10_gram6_checked

private theorem box27928_10_gram7_run : box27928_10_gram3_right.bind (run row27928Orientation.signs 0 0x0) = box27928_10_gram3_right :=
  run_from_zero row27928Orientation.signs 0 box27928_10_gram3_right

private def box27928_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram3_right 0 0 1 9 (50353556073073) false).map Grid.toRows)
private def box27928_10_gram7_left : Option (Grid 12) := box27928_10_gram7_leftRows.map Grid.ofRows
private theorem box27928_10_gram7_left_eq : splitChild? row27928Orientation.signs box27928_10_gram3_right 0 0 1 9 (50353556073073) false = box27928_10_gram7_left := by decide +kernel

private def box27928_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram3_right 0 0 1 9 (50353556073073) true).map Grid.toRows)
private def box27928_10_gram7_right : Option (Grid 12) := box27928_10_gram7_rightRows.map Grid.ofRows
private theorem box27928_10_gram7_right_eq : splitChild? row27928Orientation.signs box27928_10_gram3_right 0 0 1 9 (50353556073073) true = box27928_10_gram7_right := by decide +kernel

private def box27928_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram7_left.bind (run row27928Orientation.signs 23 0xb398b986b983908380919521b698b398b98352612190b398b986b698b983b398b986b9838691b398b98681938691))).map Grid.toRows)
private def box27928_10_gram8_run0 : Option (Grid 12) := box27928_10_gram8_run0Rows.map Grid.ofRows
private theorem box27928_10_gram8_run0_eq : (box27928_10_gram7_left.bind (run row27928Orientation.signs 23 0xb398b986b983908380919521b698b398b98352612190b398b986b698b983b398b986b9838691b398b98681938691)) = box27928_10_gram8_run0 := by decide +kernel

private theorem box27928_10_gram8_run : box27928_10_gram7_left.bind (run row27928Orientation.signs 23 0xb398b986b983908380919521b698b398b98352612190b398b986b698b983b398b986b9838691b398b98681938691) = box27928_10_gram8_run0 :=
  box27928_10_gram8_run0_eq

private def box27928_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram8_run0 0 0 1 6 (76609760609819) false).map Grid.toRows)
private def box27928_10_gram8_left : Option (Grid 12) := box27928_10_gram8_leftRows.map Grid.ofRows
private theorem box27928_10_gram8_left_eq : splitChild? row27928Orientation.signs box27928_10_gram8_run0 0 0 1 6 (76609760609819) false = box27928_10_gram8_left := by decide +kernel

private def box27928_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram8_run0 0 0 1 6 (76609760609819) true).map Grid.toRows)
private def box27928_10_gram8_right : Option (Grid 12) := box27928_10_gram8_rightRows.map Grid.ofRows
private theorem box27928_10_gram8_right_eq : splitChild? row27928Orientation.signs box27928_10_gram8_run0 0 0 1 6 (76609760609819) true = box27928_10_gram8_right := by decide +kernel

private def box27928_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram8_left.bind (run row27928Orientation.signs 32 0x94212190942042b7b27490834291b490b29080b3b983b0838091b051b398b196b986b98390838163b65386918091409163a9b698b398b986b9838163b65394a1a391926150616031219063b8b398a196b986b695b983b953869195619261))).map Grid.toRows)
private def box27928_10_gram9_run0 : Option (Grid 12) := box27928_10_gram9_run0Rows.map Grid.ofRows
private theorem box27928_10_gram9_run0_eq : (box27928_10_gram8_left.bind (run row27928Orientation.signs 32 0x94212190942042b7b27490834291b490b29080b3b983b0838091b051b398b196b986b98390838163b65386918091409163a9b698b398b986b9838163b65394a1a391926150616031219063b8b398a196b986b695b983b953869195619261)) = box27928_10_gram9_run0 := by decide +kernel

private def box27928_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram9_run0.bind (run row27928Orientation.signs 15 0x94212190942042b7b27490834291b490b29080b3b983b0838091b051b398))).map Grid.toRows)
private def box27928_10_gram9_run32 : Option (Grid 12) := box27928_10_gram9_run32Rows.map Grid.ofRows
private theorem box27928_10_gram9_run32_eq : (box27928_10_gram9_run0.bind (run row27928Orientation.signs 15 0x94212190942042b7b27490834291b490b29080b3b983b0838091b051b398)) = box27928_10_gram9_run32 := by decide +kernel

private theorem box27928_10_gram9_run : box27928_10_gram8_left.bind (run row27928Orientation.signs 47 0x94212190942042b7b27490834291b490b29080b3b983b0838091b051b398b196b986b98390838163b65386918091409163a9b698b398b986b9838163b65394a1a391926150616031219063b8b398a196b986b695b983b953869195619261) = box27928_10_gram9_run32 :=
  run_from_eq row27928Orientation.signs 32 15 0x94212190942042b7b27490834291b490b29080b3b983b0838091b051b398b196b986b98390838163b65386918091409163a9b698b398b986b9838163b65394a1a391926150616031219063b8b398a196b986b695b983b953869195619261 box27928_10_gram9_run0_eq (box27928_10_gram9_run32_eq)

def box27928_10_gram9 : Tree 12 := .close 47 0x94212190942042b7b27490834291b490b29080b3b983b0838091b051b398b196b986b98390838163b65386918091409163a9b698b398b986b9838163b65394a1a391926150616031219063b8b398a196b986b695b983b953869195619261
private theorem box27928_10_gram9_checked : box27928_10_gram9.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27928_10_gram9_run (by decide +kernel)

private def box27928_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram8_right.bind (run row27928Orientation.signs 19 0xb398b983b398b986b186b695b98384a9b398b98394a1a031b398a196b1656083b95386919561))).map Grid.toRows)
private def box27928_10_gram10_run0 : Option (Grid 12) := box27928_10_gram10_run0Rows.map Grid.ofRows
private theorem box27928_10_gram10_run0_eq : (box27928_10_gram8_right.bind (run row27928Orientation.signs 19 0xb398b983b398b986b186b695b98384a9b398b98394a1a031b398a196b1656083b95386919561)) = box27928_10_gram10_run0 := by decide +kernel

private theorem box27928_10_gram10_run : box27928_10_gram8_right.bind (run row27928Orientation.signs 19 0xb398b983b398b986b186b695b98384a9b398b98394a1a031b398a196b1656083b95386919561) = box27928_10_gram10_run0 :=
  box27928_10_gram10_run0_eq

private def box27928_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram10_run0 0 0 1 9 (39475868236707) false).map Grid.toRows)
private def box27928_10_gram10_left : Option (Grid 12) := box27928_10_gram10_leftRows.map Grid.ofRows
private theorem box27928_10_gram10_left_eq : splitChild? row27928Orientation.signs box27928_10_gram10_run0 0 0 1 9 (39475868236707) false = box27928_10_gram10_left := by decide +kernel

private def box27928_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram10_run0 0 0 1 9 (39475868236707) true).map Grid.toRows)
private def box27928_10_gram10_right : Option (Grid 12) := box27928_10_gram10_rightRows.map Grid.ofRows
private theorem box27928_10_gram10_right_eq : splitChild? row27928Orientation.signs box27928_10_gram10_run0 0 0 1 9 (39475868236707) true = box27928_10_gram10_right := by decide +kernel

private def box27928_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram10_left.bind (run row27928Orientation.signs 32 0xb1a4ba93b983b472b491b2914291b261b398b19842b7ba96a396b196b986b98394a1b6918691b491a391b291b490219063b8b398b198a196b986b186b6958193b083b953b65394a1869163919561b061))).map Grid.toRows)
private def box27928_10_gram11_run0 : Option (Grid 12) := box27928_10_gram11_run0Rows.map Grid.ofRows
private theorem box27928_10_gram11_run0_eq : (box27928_10_gram10_left.bind (run row27928Orientation.signs 32 0xb1a4ba93b983b472b491b2914291b261b398b19842b7ba96a396b196b986b98394a1b6918691b491a391b291b490219063b8b398b198a196b986b186b6958193b083b953b65394a1869163919561b061)) = box27928_10_gram11_run0 := by decide +kernel

private def box27928_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram11_run0.bind (run row27928Orientation.signs 8 0xb1a4ba93b983b472b491b2914291b261))).map Grid.toRows)
private def box27928_10_gram11_run32 : Option (Grid 12) := box27928_10_gram11_run32Rows.map Grid.ofRows
private theorem box27928_10_gram11_run32_eq : (box27928_10_gram11_run0.bind (run row27928Orientation.signs 8 0xb1a4ba93b983b472b491b2914291b261)) = box27928_10_gram11_run32 := by decide +kernel

private theorem box27928_10_gram11_run : box27928_10_gram10_left.bind (run row27928Orientation.signs 40 0xb1a4ba93b983b472b491b2914291b261b398b19842b7ba96a396b196b986b98394a1b6918691b491a391b291b490219063b8b398b198a196b986b186b6958193b083b953b65394a1869163919561b061) = box27928_10_gram11_run32 :=
  run_from_eq row27928Orientation.signs 32 8 0xb1a4ba93b983b472b491b2914291b261b398b19842b7ba96a396b196b986b98394a1b6918691b491a391b291b490219063b8b398b198a196b986b186b6958193b083b953b65394a1869163919561b061 box27928_10_gram11_run0_eq (box27928_10_gram11_run32_eq)

def box27928_10_gram11 : Tree 12 := .close 40 0xb1a4ba93b983b472b491b2914291b261b398b19842b7ba96a396b196b986b98394a1b6918691b491a391b291b490219063b8b398b198a196b986b186b6958193b083b953b65394a1869163919561b061
private theorem box27928_10_gram11_checked : box27928_10_gram11.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27928_10_gram11_run (by decide +kernel)

private def box27928_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram10_right.bind (run row27928Orientation.signs 32 0x82748764764284916491429194212190942042b7b28390833291809140919261b4902190b398b986b695b983b083908394a186918291429180914091b06194a02190b398a196b986b186b6958193b9836083b95386916391a09180916091409195619031))).map Grid.toRows)
private def box27928_10_gram12_run0 : Option (Grid 12) := box27928_10_gram12_run0Rows.map Grid.ofRows
private theorem box27928_10_gram12_run0_eq : (box27928_10_gram10_right.bind (run row27928Orientation.signs 32 0x82748764764284916491429194212190942042b7b28390833291809140919261b4902190b398b986b695b983b083908394a186918291429180914091b06194a02190b398a196b986b186b6958193b9836083b95386916391a09180916091409195619031)) = box27928_10_gram12_run0 := by decide +kernel

private def box27928_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram12_run0.bind (run row27928Orientation.signs 18 0x82748764764284916491429194212190942042b7b28390833291809140919261b4902190))).map Grid.toRows)
private def box27928_10_gram12_run32 : Option (Grid 12) := box27928_10_gram12_run32Rows.map Grid.ofRows
private theorem box27928_10_gram12_run32_eq : (box27928_10_gram12_run0.bind (run row27928Orientation.signs 18 0x82748764764284916491429194212190942042b7b28390833291809140919261b4902190)) = box27928_10_gram12_run32 := by decide +kernel

private theorem box27928_10_gram12_run : box27928_10_gram10_right.bind (run row27928Orientation.signs 50 0x82748764764284916491429194212190942042b7b28390833291809140919261b4902190b398b986b695b983b083908394a186918291429180914091b06194a02190b398a196b986b186b6958193b9836083b95386916391a09180916091409195619031) = box27928_10_gram12_run32 :=
  run_from_eq row27928Orientation.signs 32 18 0x82748764764284916491429194212190942042b7b28390833291809140919261b4902190b398b986b695b983b083908394a186918291429180914091b06194a02190b398a196b986b186b6958193b9836083b95386916391a09180916091409195619031 box27928_10_gram12_run0_eq (box27928_10_gram12_run32_eq)

def box27928_10_gram12 : Tree 12 := .close 50 0x82748764764284916491429194212190942042b7b28390833291809140919261b4902190b398b986b695b983b083908394a186918291429180914091b06194a02190b398a196b986b186b6958193b9836083b95386916391a09180916091409195619031
private theorem box27928_10_gram12_checked : box27928_10_gram12.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram12_run (by decide +kernel)

def box27928_10_gram10 : Tree 12 := .split 19 0xb398b983b398b986b186b695b98384a9b398b98394a1a031b398a196b1656083b95386919561 1 9 (39475868236707) box27928_10_gram11 box27928_10_gram12
private theorem box27928_10_gram10_checked : box27928_10_gram10.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box27928_10_gram10_run box27928_10_gram10_left_eq box27928_10_gram10_right_eq box27928_10_gram11_checked box27928_10_gram12_checked

def box27928_10_gram8 : Tree 12 := .split 23 0xb398b986b983908380919521b698b398b98352612190b398b986b698b983b398b986b9838691b398b98681938691 1 6 (76609760609819) box27928_10_gram9 box27928_10_gram10
private theorem box27928_10_gram8_checked : box27928_10_gram8.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box27928_10_gram8_run box27928_10_gram8_left_eq box27928_10_gram8_right_eq box27928_10_gram9_checked box27928_10_gram10_checked

private def box27928_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram7_right.bind (run row27928Orientation.signs 8 0xa062a291a19681936091526190312190))).map Grid.toRows)
private def box27928_10_gram13_run0 : Option (Grid 12) := box27928_10_gram13_run0Rows.map Grid.ofRows
private theorem box27928_10_gram13_run0_eq : (box27928_10_gram7_right.bind (run row27928Orientation.signs 8 0xa062a291a19681936091526190312190)) = box27928_10_gram13_run0 := by decide +kernel

private theorem box27928_10_gram13_run : box27928_10_gram7_right.bind (run row27928Orientation.signs 8 0xa062a291a19681936091526190312190) = box27928_10_gram13_run0 :=
  box27928_10_gram13_run0_eq

private def box27928_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram13_run0 0 0 1 6 (76609760609819) false).map Grid.toRows)
private def box27928_10_gram13_left : Option (Grid 12) := box27928_10_gram13_leftRows.map Grid.ofRows
private theorem box27928_10_gram13_left_eq : splitChild? row27928Orientation.signs box27928_10_gram13_run0 0 0 1 6 (76609760609819) false = box27928_10_gram13_left := by decide +kernel

private def box27928_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram13_run0 0 0 1 6 (76609760609819) true).map Grid.toRows)
private def box27928_10_gram13_right : Option (Grid 12) := box27928_10_gram13_rightRows.map Grid.ofRows
private theorem box27928_10_gram13_right_eq : splitChild? row27928Orientation.signs box27928_10_gram13_run0 0 0 1 6 (76609760609819) true = box27928_10_gram13_right := by decide +kernel

private def box27928_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram13_left.bind (run row27928Orientation.signs 19 0xb398409194a0b983a0624091b398a296b986b68594a185619261a19686916091603195212190))).map Grid.toRows)
private def box27928_10_gram14_run0 : Option (Grid 12) := box27928_10_gram14_run0Rows.map Grid.ofRows
private theorem box27928_10_gram14_run0_eq : (box27928_10_gram13_left.bind (run row27928Orientation.signs 19 0xb398409194a0b983a0624091b398a296b986b68594a185619261a19686916091603195212190)) = box27928_10_gram14_run0 := by decide +kernel

private theorem box27928_10_gram14_run : box27928_10_gram13_left.bind (run row27928Orientation.signs 19 0xb398409194a0b983a0624091b398a296b986b68594a185619261a19686916091603195212190) = box27928_10_gram14_run0 :=
  box27928_10_gram14_run0_eq

private def box27928_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram14_run0 0 0 1 9 (61231243909439) false).map Grid.toRows)
private def box27928_10_gram14_left : Option (Grid 12) := box27928_10_gram14_leftRows.map Grid.ofRows
private theorem box27928_10_gram14_left_eq : splitChild? row27928Orientation.signs box27928_10_gram14_run0 0 0 1 9 (61231243909439) false = box27928_10_gram14_left := by decide +kernel

private def box27928_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram14_run0 0 0 1 9 (61231243909439) true).map Grid.toRows)
private def box27928_10_gram14_right : Option (Grid 12) := box27928_10_gram14_rightRows.map Grid.ofRows
private theorem box27928_10_gram14_right_eq : splitChild? row27928Orientation.signs box27928_10_gram14_run0 0 0 1 9 (61231243909439) true = box27928_10_gram14_right := by decide +kernel

private def box27928_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram14_left.bind (run row27928Orientation.signs 32 0x642042b7b28360836491829132914091926194a0b4902190b398b986b0a5b695ba65b983b08390838691a09180914091506194a0b398a596a196ba86b986b6958193b9838691a0916091409195619261903194a0))).map Grid.toRows)
private def box27928_10_gram15_run0 : Option (Grid 12) := box27928_10_gram15_run0Rows.map Grid.ofRows
private theorem box27928_10_gram15_run0_eq : (box27928_10_gram14_left.bind (run row27928Orientation.signs 32 0x642042b7b28360836491829132914091926194a0b4902190b398b986b0a5b695ba65b983b08390838691a09180914091506194a0b398a596a196ba86b986b6958193b9838691a0916091409195619261903194a0)) = box27928_10_gram15_run0 := by decide +kernel

private def box27928_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram15_run0.bind (run row27928Orientation.signs 10 0x642042b7b28360836491829132914091926194a0))).map Grid.toRows)
private def box27928_10_gram15_run32 : Option (Grid 12) := box27928_10_gram15_run32Rows.map Grid.ofRows
private theorem box27928_10_gram15_run32_eq : (box27928_10_gram15_run0.bind (run row27928Orientation.signs 10 0x642042b7b28360836491829132914091926194a0)) = box27928_10_gram15_run32 := by decide +kernel

private theorem box27928_10_gram15_run : box27928_10_gram14_left.bind (run row27928Orientation.signs 42 0x642042b7b28360836491829132914091926194a0b4902190b398b986b0a5b695ba65b983b08390838691a09180914091506194a0b398a596a196ba86b986b6958193b9838691a0916091409195619261903194a0) = box27928_10_gram15_run32 :=
  run_from_eq row27928Orientation.signs 32 10 0x642042b7b28360836491829132914091926194a0b4902190b398b986b0a5b695ba65b983b08390838691a09180914091506194a0b398a596a196ba86b986b6958193b9838691a0916091409195619261903194a0 box27928_10_gram15_run0_eq (box27928_10_gram15_run32_eq)

def box27928_10_gram15 : Tree 12 := .close 42 0x642042b7b28360836491829132914091926194a0b4902190b398b986b0a5b695ba65b983b08390838691a09180914091506194a0b398a596a196ba86b986b6958193b9838691a0916091409195619261903194a0
private theorem box27928_10_gram15_checked : box27928_10_gram15.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box27928_10_gram15_run (by decide +kernel)

private def box27928_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram14_right.bind (run row27928Orientation.signs 32 0x84728742849142918421942042b7b2838732829140918261326194a0b4902190b986b386b0a5b6857364b98373827362a0627642869164914391829142913291a091409185619261506194a02190a596a296a196ba86b386b6958193b983b083a0628691639180916091409195619261903194a0))).map Grid.toRows)
private def box27928_10_gram16_run0 : Option (Grid 12) := box27928_10_gram16_run0Rows.map Grid.ofRows
private theorem box27928_10_gram16_run0_eq : (box27928_10_gram14_right.bind (run row27928Orientation.signs 32 0x84728742849142918421942042b7b2838732829140918261326194a0b4902190b986b386b0a5b6857364b98373827362a0627642869164914391829142913291a091409185619261506194a02190a596a296a196ba86b386b6958193b983b083a0628691639180916091409195619261903194a0)) = box27928_10_gram16_run0 := by decide +kernel

private def box27928_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram16_run0.bind (run row27928Orientation.signs 26 0x84728742849142918421942042b7b2838732829140918261326194a0b4902190b986b386b0a5b6857364b98373827362a0627642))).map Grid.toRows)
private def box27928_10_gram16_run32 : Option (Grid 12) := box27928_10_gram16_run32Rows.map Grid.ofRows
private theorem box27928_10_gram16_run32_eq : (box27928_10_gram16_run0.bind (run row27928Orientation.signs 26 0x84728742849142918421942042b7b2838732829140918261326194a0b4902190b986b386b0a5b6857364b98373827362a0627642)) = box27928_10_gram16_run32 := by decide +kernel

private theorem box27928_10_gram16_run : box27928_10_gram14_right.bind (run row27928Orientation.signs 58 0x84728742849142918421942042b7b2838732829140918261326194a0b4902190b986b386b0a5b6857364b98373827362a0627642869164914391829142913291a091409185619261506194a02190a596a296a196ba86b386b6958193b983b083a0628691639180916091409195619261903194a0) = box27928_10_gram16_run32 :=
  run_from_eq row27928Orientation.signs 32 26 0x84728742849142918421942042b7b2838732829140918261326194a0b4902190b986b386b0a5b6857364b98373827362a0627642869164914391829142913291a091409185619261506194a02190a596a296a196ba86b386b6958193b983b083a0628691639180916091409195619261903194a0 box27928_10_gram16_run0_eq (box27928_10_gram16_run32_eq)

def box27928_10_gram16 : Tree 12 := .close 58 0x84728742849142918421942042b7b2838732829140918261326194a0b4902190b986b386b0a5b6857364b98373827362a0627642869164914391829142913291a091409185619261506194a02190a596a296a196ba86b386b6958193b983b083a0628691639180916091409195619261903194a0
private theorem box27928_10_gram16_checked : box27928_10_gram16.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram16_run (by decide +kernel)

def box27928_10_gram14 : Tree 12 := .split 19 0xb398409194a0b983a0624091b398a296b986b68594a185619261a19686916091603195212190 1 9 (61231243909439) box27928_10_gram15 box27928_10_gram16
private theorem box27928_10_gram14_checked : box27928_10_gram14.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box27928_10_gram14_run box27928_10_gram14_left_eq box27928_10_gram14_right_eq box27928_10_gram15_checked box27928_10_gram16_checked

private def box27928_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram13_right.bind (run row27928Orientation.signs 28 0x409194a0409194a0a2968463a062649143914091926194a02190841094a6a296a196a0628691a291a0918091609143619261643160312190))).map Grid.toRows)
private def box27928_10_gram17_run0 : Option (Grid 12) := box27928_10_gram17_run0Rows.map Grid.ofRows
private theorem box27928_10_gram17_run0_eq : (box27928_10_gram13_right.bind (run row27928Orientation.signs 28 0x409194a0409194a0a2968463a062649143914091926194a02190841094a6a296a196a0628691a291a0918091609143619261643160312190)) = box27928_10_gram17_run0 := by decide +kernel

private theorem box27928_10_gram17_run : box27928_10_gram13_right.bind (run row27928Orientation.signs 28 0x409194a0409194a0a2968463a062649143914091926194a02190841094a6a296a196a0628691a291a0918091609143619261643160312190) = box27928_10_gram17_run0 :=
  box27928_10_gram17_run0_eq

private def box27928_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram17_run0 0 0 1 9 (61231243909439) false).map Grid.toRows)
private def box27928_10_gram17_left : Option (Grid 12) := box27928_10_gram17_leftRows.map Grid.ofRows
private theorem box27928_10_gram17_left_eq : splitChild? row27928Orientation.signs box27928_10_gram17_run0 0 0 1 9 (61231243909439) false = box27928_10_gram17_left := by decide +kernel

private def box27928_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram17_run0 0 0 1 9 (61231243909439) true).map Grid.toRows)
private def box27928_10_gram17_right : Option (Grid 12) := box27928_10_gram17_rightRows.map Grid.ofRows
private theorem box27928_10_gram17_right_eq : splitChild? row27928Orientation.signs box27928_10_gram17_run0 0 0 1 9 (61231243909439) true = box27928_10_gram17_right := by decide +kernel

private def box27928_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram17_left.bind (run row27928Orientation.signs 32 0x42b7b486b283b65384916491829142913291326194a0219084b7b486b386b68587649083a06276428691849164914291a09180914091856153619261852194a02190a196819360835263a0628691639182913291a091809160914091903194a0))).map Grid.toRows)
private def box27928_10_gram18_run0 : Option (Grid 12) := box27928_10_gram18_run0Rows.map Grid.ofRows
private theorem box27928_10_gram18_run0_eq : (box27928_10_gram17_left.bind (run row27928Orientation.signs 32 0x42b7b486b283b65384916491829142913291326194a0219084b7b486b386b68587649083a06276428691849164914291a09180914091856153619261852194a02190a196819360835263a0628691639182913291a091809160914091903194a0)) = box27928_10_gram18_run0 := by decide +kernel

private def box27928_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram18_run0.bind (run row27928Orientation.signs 16 0x42b7b486b283b65384916491829142913291326194a0219084b7b486b386b685))).map Grid.toRows)
private def box27928_10_gram18_run32 : Option (Grid 12) := box27928_10_gram18_run32Rows.map Grid.ofRows
private theorem box27928_10_gram18_run32_eq : (box27928_10_gram18_run0.bind (run row27928Orientation.signs 16 0x42b7b486b283b65384916491829142913291326194a0219084b7b486b386b685)) = box27928_10_gram18_run32 := by decide +kernel

private theorem box27928_10_gram18_run : box27928_10_gram17_left.bind (run row27928Orientation.signs 48 0x42b7b486b283b65384916491829142913291326194a0219084b7b486b386b68587649083a06276428691849164914291a09180914091856153619261852194a02190a196819360835263a0628691639182913291a091809160914091903194a0) = box27928_10_gram18_run32 :=
  run_from_eq row27928Orientation.signs 32 16 0x42b7b486b283b65384916491829142913291326194a0219084b7b486b386b68587649083a06276428691849164914291a09180914091856153619261852194a02190a196819360835263a0628691639182913291a091809160914091903194a0 box27928_10_gram18_run0_eq (box27928_10_gram18_run32_eq)

def box27928_10_gram18 : Tree 12 := .close 48 0x42b7b486b283b65384916491829142913291326194a0219084b7b486b386b68587649083a06276428691849164914291a09180914091856153619261852194a02190a196819360835263a0628691639182913291a091809160914091903194a0
private theorem box27928_10_gram18_checked : box27928_10_gram18.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box27928_10_gram18_run (by decide +kernel)

private def box27928_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram17_right.bind (run row27928Orientation.signs 32 0x4287827487648472874276428732869184916491829142919261326194a02190736481937362a062764264916391439142913291a0916091409194619261903194a02190))).map Grid.toRows)
private def box27928_10_gram19_run0 : Option (Grid 12) := box27928_10_gram19_run0Rows.map Grid.ofRows
private theorem box27928_10_gram19_run0_eq : (box27928_10_gram17_right.bind (run row27928Orientation.signs 32 0x4287827487648472874276428732869184916491829142919261326194a02190736481937362a062764264916391439142913291a0916091409194619261903194a02190)) = box27928_10_gram19_run0 := by decide +kernel

private def box27928_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram19_run0.bind (run row27928Orientation.signs 2 0x42878274))).map Grid.toRows)
private def box27928_10_gram19_run32 : Option (Grid 12) := box27928_10_gram19_run32Rows.map Grid.ofRows
private theorem box27928_10_gram19_run32_eq : (box27928_10_gram19_run0.bind (run row27928Orientation.signs 2 0x42878274)) = box27928_10_gram19_run32 := by decide +kernel

private theorem box27928_10_gram19_run : box27928_10_gram17_right.bind (run row27928Orientation.signs 34 0x4287827487648472874276428732869184916491829142919261326194a02190736481937362a062764264916391439142913291a0916091409194619261903194a02190) = box27928_10_gram19_run32 :=
  run_from_eq row27928Orientation.signs 32 2 0x4287827487648472874276428732869184916491829142919261326194a02190736481937362a062764264916391439142913291a0916091409194619261903194a02190 box27928_10_gram19_run0_eq (box27928_10_gram19_run32_eq)

def box27928_10_gram19 : Tree 12 := .close 34 0x4287827487648472874276428732869184916491829142919261326194a02190736481937362a062764264916391439142913291a0916091409194619261903194a02190
private theorem box27928_10_gram19_checked : box27928_10_gram19.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box27928_10_gram19_run (by decide +kernel)

def box27928_10_gram17 : Tree 12 := .split 28 0x409194a0409194a0a2968463a062649143914091926194a02190841094a6a296a196a0628691a291a0918091609143619261643160312190 1 9 (61231243909439) box27928_10_gram18 box27928_10_gram19
private theorem box27928_10_gram17_checked : box27928_10_gram17.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box27928_10_gram17_run box27928_10_gram17_left_eq box27928_10_gram17_right_eq box27928_10_gram18_checked box27928_10_gram19_checked

def box27928_10_gram13 : Tree 12 := .split 8 0xa062a291a19681936091526190312190 1 6 (76609760609819) box27928_10_gram14 box27928_10_gram17
private theorem box27928_10_gram13_checked : box27928_10_gram13.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box27928_10_gram13_run box27928_10_gram13_left_eq box27928_10_gram13_right_eq box27928_10_gram14_checked box27928_10_gram17_checked

def box27928_10_gram7 : Tree 12 := .split 0 0x0 1 9 (50353556073073) box27928_10_gram8 box27928_10_gram13
private theorem box27928_10_gram7_checked : box27928_10_gram7.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box27928_10_gram7_run box27928_10_gram7_left_eq box27928_10_gram7_right_eq box27928_10_gram8_checked box27928_10_gram13_checked

def box27928_10_gram3 : Tree 12 := .split 0 0x0 1 6 (59208413361296) box27928_10_gram4 box27928_10_gram7
theorem box27928_10_gram3_checked : box27928_10_gram3.checkToFrom row27928Orientation.signs (fun _ => false) box27928_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box27928_10_gram3_run box27928_10_gram3_left_eq box27928_10_gram3_right_eq box27928_10_gram4_checked box27928_10_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
