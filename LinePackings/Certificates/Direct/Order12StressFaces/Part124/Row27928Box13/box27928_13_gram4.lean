module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box13.Bounds

/-! # Gram checks for row 27928 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_13_gram4_run : box27928_13_gram3_left.bind (run row27928Orientation.signs 0 0x0) = box27928_13_gram3_left :=
  run_from_zero row27928Orientation.signs 0 box27928_13_gram3_left

private def box27928_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram3_left 0 0 1 9 (52714992238780) false).map Grid.toRows)
private def box27928_13_gram4_left : Option (Grid 12) := box27928_13_gram4_leftRows.map Grid.ofRows
private theorem box27928_13_gram4_left_eq : splitChild? row27928Orientation.signs box27928_13_gram3_left 0 0 1 9 (52714992238780) false = box27928_13_gram4_left := by decide +kernel

private def box27928_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram3_left 0 0 1 9 (52714992238780) true).map Grid.toRows)
private def box27928_13_gram4_right : Option (Grid 12) := box27928_13_gram4_rightRows.map Grid.ofRows
private theorem box27928_13_gram4_right_eq : splitChild? row27928Orientation.signs box27928_13_gram3_left 0 0 1 9 (52714992238780) true = box27928_13_gram4_right := by decide +kernel

private def box27928_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram4_left.bind (run row27928Orientation.signs 6 0x619363b8b398b98686918193))).map Grid.toRows)
private def box27928_13_gram5_run0 : Option (Grid 12) := box27928_13_gram5_run0Rows.map Grid.ofRows
private theorem box27928_13_gram5_run0_eq : (box27928_13_gram4_left.bind (run row27928Orientation.signs 6 0x619363b8b398b98686918193)) = box27928_13_gram5_run0 := by decide +kernel

private theorem box27928_13_gram5_run : box27928_13_gram4_left.bind (run row27928Orientation.signs 6 0x619363b8b398b98686918193) = box27928_13_gram5_run0 :=
  box27928_13_gram5_run0_eq

def box27928_13_gram5 : Tree 12 := .close 6 0x619363b8b398b98686918193
private theorem box27928_13_gram5_checked : box27928_13_gram5.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27928_13_gram5_run (by decide +kernel)

private def box27928_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram4_right.bind (run row27928Orientation.signs 28 0xb398b986b98390838091b698b398b98390838091b398b986b9839083809163b8b698b398b983b0839083869180918031b398b98681938691))).map Grid.toRows)
private def box27928_13_gram6_run0 : Option (Grid 12) := box27928_13_gram6_run0Rows.map Grid.ofRows
private theorem box27928_13_gram6_run0_eq : (box27928_13_gram4_right.bind (run row27928Orientation.signs 28 0xb398b986b98390838091b698b398b98390838091b398b986b9839083809163b8b698b398b983b0839083869180918031b398b98681938691)) = box27928_13_gram6_run0 := by decide +kernel

private theorem box27928_13_gram6_run : box27928_13_gram4_right.bind (run row27928Orientation.signs 28 0xb398b986b98390838091b698b398b98390838091b398b986b9839083809163b8b698b398b983b0839083869180918031b398b98681938691) = box27928_13_gram6_run0 :=
  box27928_13_gram6_run0_eq

private def box27928_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram6_run0 0 0 1 6 (44999023496114) false).map Grid.toRows)
private def box27928_13_gram6_left : Option (Grid 12) := box27928_13_gram6_leftRows.map Grid.ofRows
private theorem box27928_13_gram6_left_eq : splitChild? row27928Orientation.signs box27928_13_gram6_run0 0 0 1 6 (44999023496114) false = box27928_13_gram6_left := by decide +kernel

private def box27928_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram6_run0 0 0 1 6 (44999023496114) true).map Grid.toRows)
private def box27928_13_gram6_right : Option (Grid 12) := box27928_13_gram6_rightRows.map Grid.ofRows
private theorem box27928_13_gram6_right_eq : splitChild? row27928Orientation.signs box27928_13_gram6_run0 0 0 1 6 (44999023496114) true = box27928_13_gram6_right := by decide +kernel

private def box27928_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram6_left.bind (run row27928Orientation.signs 17 0x91636153536163b8b398b9868693b983b653536163b8b398b986b983b65386915361))).map Grid.toRows)
private def box27928_13_gram7_run0 : Option (Grid 12) := box27928_13_gram7_run0Rows.map Grid.ofRows
private theorem box27928_13_gram7_run0_eq : (box27928_13_gram6_left.bind (run row27928Orientation.signs 17 0x91636153536163b8b398b9868693b983b653536163b8b398b986b983b65386915361)) = box27928_13_gram7_run0 := by decide +kernel

private theorem box27928_13_gram7_run : box27928_13_gram6_left.bind (run row27928Orientation.signs 17 0x91636153536163b8b398b9868693b983b653536163b8b398b986b983b65386915361) = box27928_13_gram7_run0 :=
  box27928_13_gram7_run0_eq

def box27928_13_gram7 : Tree 12 := .close 17 0x91636153536163b8b398b9868693b983b653536163b8b398b986b983b65386915361
private theorem box27928_13_gram7_checked : box27928_13_gram7.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box27928_13_gram7_run (by decide +kernel)

private def box27928_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram6_right.bind (run row27928Orientation.signs 32 0xb698b39842b7b986b274b98342914091b05194a0b490b698b39842b7b986b186b274b9834091b05194a0b490b698b398b986b186b98342914091b05194a0b698b398b986b186b983409194a0b698b398b986b983409194a0b698b398b986b983409194a03210b698b398b986b983409194a02190b698b398b983b398b986b983409192612190b698b398b986b983b698b398b986b98394a1a09192615061a0316031219063b8b698b398a196b986b9838691))).map Grid.toRows)
private def box27928_13_gram8_run0 : Option (Grid 12) := box27928_13_gram8_run0Rows.map Grid.ofRows
private theorem box27928_13_gram8_run0_eq : (box27928_13_gram6_right.bind (run row27928Orientation.signs 32 0xb698b39842b7b986b274b98342914091b05194a0b490b698b39842b7b986b186b274b9834091b05194a0b490b698b398b986b186b98342914091b05194a0b698b398b986b186b983409194a0b698b398b986b983409194a0b698b398b986b983409194a03210b698b398b986b983409194a02190b698b398b983b398b986b983409192612190b698b398b986b983b698b398b986b98394a1a09192615061a0316031219063b8b698b398a196b986b9838691)) = box27928_13_gram8_run0 := by decide +kernel

private def box27928_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram8_run0.bind (run row27928Orientation.signs 32 0xb698b39842b7b986b274b98342914091b05194a0b490b698b39842b7b986b186b274b9834091b05194a0b490b698b398b986b186b98342914091b05194a0b698b398b986b186b983409194a0b698b398b986b983409194a0b698b398b986b983409194a03210b698b398b986b983409194a0))).map Grid.toRows)
private def box27928_13_gram8_run32 : Option (Grid 12) := box27928_13_gram8_run32Rows.map Grid.ofRows
private theorem box27928_13_gram8_run32_eq : (box27928_13_gram8_run0.bind (run row27928Orientation.signs 32 0xb698b39842b7b986b274b98342914091b05194a0b490b698b39842b7b986b186b274b9834091b05194a0b490b698b398b986b186b98342914091b05194a0b698b398b986b186b983409194a0b698b398b986b983409194a0b698b398b986b983409194a03210b698b398b986b983409194a0)) = box27928_13_gram8_run32 := by decide +kernel

private def box27928_13_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram8_run32.bind (run row27928Orientation.signs 25 0xb698b39842b7b986b274b98342914091b05194a0b490b698b39842b7b986b186b274b9834091b05194a0b490b698b398b986))).map Grid.toRows)
private def box27928_13_gram8_run64 : Option (Grid 12) := box27928_13_gram8_run64Rows.map Grid.ofRows
private theorem box27928_13_gram8_run64_eq : (box27928_13_gram8_run32.bind (run row27928Orientation.signs 25 0xb698b39842b7b986b274b98342914091b05194a0b490b698b39842b7b986b186b274b9834091b05194a0b490b698b398b986)) = box27928_13_gram8_run64 := by decide +kernel

private theorem box27928_13_gram8_run : box27928_13_gram6_right.bind (run row27928Orientation.signs 89 0xb698b39842b7b986b274b98342914091b05194a0b490b698b39842b7b986b186b274b9834091b05194a0b490b698b398b986b186b98342914091b05194a0b698b398b986b186b983409194a0b698b398b986b983409194a0b698b398b986b983409194a03210b698b398b986b983409194a02190b698b398b983b398b986b983409192612190b698b398b986b983b698b398b986b98394a1a09192615061a0316031219063b8b698b398a196b986b9838691) = box27928_13_gram8_run64 :=
  run_from_eq row27928Orientation.signs 32 57 0xb698b39842b7b986b274b98342914091b05194a0b490b698b39842b7b986b186b274b9834091b05194a0b490b698b398b986b186b98342914091b05194a0b698b398b986b186b983409194a0b698b398b986b983409194a0b698b398b986b983409194a03210b698b398b986b983409194a02190b698b398b983b398b986b983409192612190b698b398b986b983b698b398b986b98394a1a09192615061a0316031219063b8b698b398a196b986b9838691 box27928_13_gram8_run0_eq (run_from_eq row27928Orientation.signs 32 25 0xb698b39842b7b986b274b98342914091b05194a0b490b698b39842b7b986b186b274b9834091b05194a0b490b698b398b986b186b98342914091b05194a0b698b398b986b186b983409194a0b698b398b986b983409194a0b698b398b986b983409194a03210b698b398b986b983409194a0 box27928_13_gram8_run32_eq (box27928_13_gram8_run64_eq))

private def box27928_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram8_run64 0 0 1 9 (63230607287136) false).map Grid.toRows)
private def box27928_13_gram8_left : Option (Grid 12) := box27928_13_gram8_leftRows.map Grid.ofRows
private theorem box27928_13_gram8_left_eq : splitChild? row27928Orientation.signs box27928_13_gram8_run64 0 0 1 9 (63230607287136) false = box27928_13_gram8_left := by decide +kernel

private def box27928_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram8_run64 0 0 1 9 (63230607287136) true).map Grid.toRows)
private def box27928_13_gram8_right : Option (Grid 12) := box27928_13_gram8_rightRows.map Grid.ofRows
private theorem box27928_13_gram8_right_eq : splitChild? row27928Orientation.signs box27928_13_gram8_run64 0 0 1 9 (63230607287136) true = box27928_13_gram8_right := by decide +kernel

private def box27928_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram8_left.bind (run row27928Orientation.signs 15 0x6042649142914091603194212190942063b842b7b2838691829132919261))).map Grid.toRows)
private def box27928_13_gram9_run0 : Option (Grid 12) := box27928_13_gram9_run0Rows.map Grid.ofRows
private theorem box27928_13_gram9_run0_eq : (box27928_13_gram8_left.bind (run row27928Orientation.signs 15 0x6042649142914091603194212190942063b842b7b2838691829132919261)) = box27928_13_gram9_run0 := by decide +kernel

private theorem box27928_13_gram9_run : box27928_13_gram8_left.bind (run row27928Orientation.signs 15 0x6042649142914091603194212190942063b842b7b2838691829132919261) = box27928_13_gram9_run0 :=
  box27928_13_gram9_run0_eq

def box27928_13_gram9 : Tree 12 := .close 15 0x6042649142914091603194212190942063b842b7b2838691829132919261
private theorem box27928_13_gram9_checked : box27928_13_gram9.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27928_13_gram9_run (by decide +kernel)

private def box27928_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram8_right.bind (run row27928Orientation.signs 30 0x90b4b094b983b043b472439142914091926194a0b2902190b940b39842b7b986b274b983b083b09286914291a091809140919261903194a0b4902190))).map Grid.toRows)
private def box27928_13_gram10_run0 : Option (Grid 12) := box27928_13_gram10_run0Rows.map Grid.ofRows
private theorem box27928_13_gram10_run0_eq : (box27928_13_gram8_right.bind (run row27928Orientation.signs 30 0x90b4b094b983b043b472439142914091926194a0b2902190b940b39842b7b986b274b983b083b09286914291a091809140919261903194a0b4902190)) = box27928_13_gram10_run0 := by decide +kernel

private theorem box27928_13_gram10_run : box27928_13_gram8_right.bind (run row27928Orientation.signs 30 0x90b4b094b983b043b472439142914091926194a0b2902190b940b39842b7b986b274b983b083b09286914291a091809140919261903194a0b4902190) = box27928_13_gram10_run0 :=
  box27928_13_gram10_run0_eq

def box27928_13_gram10 : Tree 12 := .close 30 0x90b4b094b983b043b472439142914091926194a0b2902190b940b39842b7b986b274b983b083b09286914291a091809140919261903194a0b4902190
private theorem box27928_13_gram10_checked : box27928_13_gram10.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram10_run (by decide +kernel)

def box27928_13_gram8 : Tree 12 := .split 89 0xb698b39842b7b986b274b98342914091b05194a0b490b698b39842b7b986b186b274b9834091b05194a0b490b698b398b986b186b98342914091b05194a0b698b398b986b186b983409194a0b698b398b986b983409194a0b698b398b986b983409194a03210b698b398b986b983409194a02190b698b398b983b398b986b983409192612190b698b398b986b983b698b398b986b98394a1a09192615061a0316031219063b8b698b398a196b986b9838691 1 9 (63230607287136) box27928_13_gram9 box27928_13_gram10
private theorem box27928_13_gram8_checked : box27928_13_gram8.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box27928_13_gram8_run box27928_13_gram8_left_eq box27928_13_gram8_right_eq box27928_13_gram9_checked box27928_13_gram10_checked

def box27928_13_gram6 : Tree 12 := .split 28 0xb398b986b98390838091b698b398b98390838091b398b986b9839083809163b8b698b398b983b0839083869180918031b398b98681938691 1 6 (44999023496114) box27928_13_gram7 box27928_13_gram8
private theorem box27928_13_gram6_checked : box27928_13_gram6.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27928_13_gram6_run box27928_13_gram6_left_eq box27928_13_gram6_right_eq box27928_13_gram7_checked box27928_13_gram8_checked

def box27928_13_gram4 : Tree 12 := .split 0 0x0 1 9 (52714992238780) box27928_13_gram5 box27928_13_gram6
theorem box27928_13_gram4_checked : box27928_13_gram4.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram4_run box27928_13_gram4_left_eq box27928_13_gram4_right_eq box27928_13_gram5_checked box27928_13_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
