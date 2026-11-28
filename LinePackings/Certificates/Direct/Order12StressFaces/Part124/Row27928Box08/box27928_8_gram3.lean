module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box08.Bounds

/-! # Gram checks for row 27928 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_8_gram3_run : box27928_8_gram2_left.bind (run row27928Orientation.signs 0 0x0) = box27928_8_gram2_left :=
  run_from_zero row27928Orientation.signs 0 box27928_8_gram2_left

private def box27928_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram2_left 0 0 1 6 (57171289115686) false).map Grid.toRows)
private def box27928_8_gram3_left : Option (Grid 12) := box27928_8_gram3_leftRows.map Grid.ofRows
private theorem box27928_8_gram3_left_eq : splitChild? row27928Orientation.signs box27928_8_gram2_left 0 0 1 6 (57171289115686) false = box27928_8_gram3_left := by decide +kernel

private def box27928_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram2_left 0 0 1 6 (57171289115686) true).map Grid.toRows)
private def box27928_8_gram3_right : Option (Grid 12) := box27928_8_gram3_rightRows.map Grid.ofRows
private theorem box27928_8_gram3_right_eq : splitChild? row27928Orientation.signs box27928_8_gram2_left 0 0 1 6 (57171289115686) true = box27928_8_gram3_right := by decide +kernel

private def box27928_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram3_left.bind (run row27928Orientation.signs 5 0xb698b983b398b9868691))).map Grid.toRows)
private def box27928_8_gram4_run0 : Option (Grid 12) := box27928_8_gram4_run0Rows.map Grid.ofRows
private theorem box27928_8_gram4_run0_eq : (box27928_8_gram3_left.bind (run row27928Orientation.signs 5 0xb698b983b398b9868691)) = box27928_8_gram4_run0 := by decide +kernel

private theorem box27928_8_gram4_run : box27928_8_gram3_left.bind (run row27928Orientation.signs 5 0xb698b983b398b9868691) = box27928_8_gram4_run0 :=
  box27928_8_gram4_run0_eq

private def box27928_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram4_run0 0 0 1 9 (48782432551908) false).map Grid.toRows)
private def box27928_8_gram4_left : Option (Grid 12) := box27928_8_gram4_leftRows.map Grid.ofRows
private theorem box27928_8_gram4_left_eq : splitChild? row27928Orientation.signs box27928_8_gram4_run0 0 0 1 9 (48782432551908) false = box27928_8_gram4_left := by decide +kernel

private def box27928_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram4_run0 0 0 1 9 (48782432551908) true).map Grid.toRows)
private def box27928_8_gram4_right : Option (Grid 12) := box27928_8_gram4_rightRows.map Grid.ofRows
private theorem box27928_8_gram4_right_eq : splitChild? row27928Orientation.signs box27928_8_gram4_run0 0 0 1 9 (48782432551908) true = box27928_8_gram4_right := by decide +kernel

private def box27928_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram4_left.bind (run row27928Orientation.signs 3 0x619363b88691))).map Grid.toRows)
private def box27928_8_gram5_run0 : Option (Grid 12) := box27928_8_gram5_run0Rows.map Grid.ofRows
private theorem box27928_8_gram5_run0_eq : (box27928_8_gram4_left.bind (run row27928Orientation.signs 3 0x619363b88691)) = box27928_8_gram5_run0 := by decide +kernel

private theorem box27928_8_gram5_run : box27928_8_gram4_left.bind (run row27928Orientation.signs 3 0x619363b88691) = box27928_8_gram5_run0 :=
  box27928_8_gram5_run0_eq

def box27928_8_gram5 : Tree 12 := .close 3 0x619363b88691
private theorem box27928_8_gram5_checked : box27928_8_gram5.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27928_8_gram5_run (by decide +kernel)

private def box27928_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram4_right.bind (run row27928Orientation.signs 32 0x942042b7b2839083809140918261326194a0b49021903210b398b986b98340919261b05194a02190b698b398b986b186b983a09140919261506194a0219063b8b698b398b986a186a086b983b0839083608394a18691a091809163b8b698b398a196b986819386919031))).map Grid.toRows)
private def box27928_8_gram6_run0 : Option (Grid 12) := box27928_8_gram6_run0Rows.map Grid.ofRows
private theorem box27928_8_gram6_run0_eq : (box27928_8_gram4_right.bind (run row27928Orientation.signs 32 0x942042b7b2839083809140918261326194a0b49021903210b398b986b98340919261b05194a02190b698b398b986b186b983a09140919261506194a0219063b8b698b398b986a186a086b983b0839083608394a18691a091809163b8b698b398a196b986819386919031)) = box27928_8_gram6_run0 := by decide +kernel

private def box27928_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram6_run0.bind (run row27928Orientation.signs 21 0x942042b7b2839083809140918261326194a0b49021903210b398b986b98340919261b05194a02190b698))).map Grid.toRows)
private def box27928_8_gram6_run32 : Option (Grid 12) := box27928_8_gram6_run32Rows.map Grid.ofRows
private theorem box27928_8_gram6_run32_eq : (box27928_8_gram6_run0.bind (run row27928Orientation.signs 21 0x942042b7b2839083809140918261326194a0b49021903210b398b986b98340919261b05194a02190b698)) = box27928_8_gram6_run32 := by decide +kernel

private theorem box27928_8_gram6_run : box27928_8_gram4_right.bind (run row27928Orientation.signs 53 0x942042b7b2839083809140918261326194a0b49021903210b398b986b98340919261b05194a02190b698b398b986b186b983a09140919261506194a0219063b8b698b398b986a186a086b983b0839083608394a18691a091809163b8b698b398a196b986819386919031) = box27928_8_gram6_run32 :=
  run_from_eq row27928Orientation.signs 32 21 0x942042b7b2839083809140918261326194a0b49021903210b398b986b98340919261b05194a02190b698b398b986b186b983a09140919261506194a0219063b8b698b398b986a186a086b983b0839083608394a18691a091809163b8b698b398a196b986819386919031 box27928_8_gram6_run0_eq (box27928_8_gram6_run32_eq)

def box27928_8_gram6 : Tree 12 := .close 53 0x942042b7b2839083809140918261326194a0b49021903210b398b986b98340919261b05194a02190b698b398b986b186b983a09140919261506194a0219063b8b698b398b986a186a086b983b0839083608394a18691a091809163b8b698b398a196b986819386919031
private theorem box27928_8_gram6_checked : box27928_8_gram6.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram6_run (by decide +kernel)

def box27928_8_gram4 : Tree 12 := .split 5 0xb698b983b398b9868691 1 9 (48782432551908) box27928_8_gram5 box27928_8_gram6
private theorem box27928_8_gram4_checked : box27928_8_gram4.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box27928_8_gram4_run box27928_8_gram4_left_eq box27928_8_gram4_right_eq box27928_8_gram5_checked box27928_8_gram6_checked

private theorem box27928_8_gram7_run : box27928_8_gram3_right.bind (run row27928Orientation.signs 0 0x0) = box27928_8_gram3_right :=
  run_from_zero row27928Orientation.signs 0 box27928_8_gram3_right

private def box27928_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram3_right 0 0 1 9 (48782432551908) false).map Grid.toRows)
private def box27928_8_gram7_left : Option (Grid 12) := box27928_8_gram7_leftRows.map Grid.ofRows
private theorem box27928_8_gram7_left_eq : splitChild? row27928Orientation.signs box27928_8_gram3_right 0 0 1 9 (48782432551908) false = box27928_8_gram7_left := by decide +kernel

private def box27928_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram3_right 0 0 1 9 (48782432551908) true).map Grid.toRows)
private def box27928_8_gram7_right : Option (Grid 12) := box27928_8_gram7_rightRows.map Grid.ofRows
private theorem box27928_8_gram7_right_eq : splitChild? row27928Orientation.signs box27928_8_gram3_right 0 0 1 9 (48782432551908) true = box27928_8_gram7_right := by decide +kernel

private def box27928_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram7_left.bind (run row27928Orientation.signs 32 0xb398b986b983908380919521b698b398b986b9839083809152612190b698b398b986b98390838091b698b398b986b98390838091b698b398b986b98390838091b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b9838691b398b98681938691))).map Grid.toRows)
private def box27928_8_gram8_run0 : Option (Grid 12) := box27928_8_gram8_run0Rows.map Grid.ofRows
private theorem box27928_8_gram8_run0_eq : (box27928_8_gram7_left.bind (run row27928Orientation.signs 32 0xb398b986b983908380919521b698b398b986b9839083809152612190b698b398b986b98390838091b698b398b986b98390838091b698b398b986b98390838091b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b9838691b398b98681938691)) = box27928_8_gram8_run0 := by decide +kernel

private def box27928_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram8_run0.bind (run row27928Orientation.signs 27 0xb398b986b983908380919521b698b398b986b9839083809152612190b698b398b986b98390838091b698b398b986b98390838091b698))).map Grid.toRows)
private def box27928_8_gram8_run32 : Option (Grid 12) := box27928_8_gram8_run32Rows.map Grid.ofRows
private theorem box27928_8_gram8_run32_eq : (box27928_8_gram8_run0.bind (run row27928Orientation.signs 27 0xb398b986b983908380919521b698b398b986b9839083809152612190b698b398b986b98390838091b698b398b986b98390838091b698)) = box27928_8_gram8_run32 := by decide +kernel

private theorem box27928_8_gram8_run : box27928_8_gram7_left.bind (run row27928Orientation.signs 59 0xb398b986b983908380919521b698b398b986b9839083809152612190b698b398b986b98390838091b698b398b986b98390838091b698b398b986b98390838091b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b9838691b398b98681938691) = box27928_8_gram8_run32 :=
  run_from_eq row27928Orientation.signs 32 27 0xb398b986b983908380919521b698b398b986b9839083809152612190b698b398b986b98390838091b698b398b986b98390838091b698b398b986b98390838091b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b9838691b398b98681938691 box27928_8_gram8_run0_eq (box27928_8_gram8_run32_eq)

private def box27928_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram8_run32 0 0 1 6 (74641416474483) false).map Grid.toRows)
private def box27928_8_gram8_left : Option (Grid 12) := box27928_8_gram8_leftRows.map Grid.ofRows
private theorem box27928_8_gram8_left_eq : splitChild? row27928Orientation.signs box27928_8_gram8_run32 0 0 1 6 (74641416474483) false = box27928_8_gram8_left := by decide +kernel

private def box27928_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram8_run32 0 0 1 6 (74641416474483) true).map Grid.toRows)
private def box27928_8_gram8_right : Option (Grid 12) := box27928_8_gram8_rightRows.map Grid.ofRows
private theorem box27928_8_gram8_right_eq : splitChild? row27928Orientation.signs box27928_8_gram8_run32 0 0 1 6 (74641416474483) true = box27928_8_gram8_right := by decide +kernel

private def box27928_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram8_left.bind (run row27928Orientation.signs 32 0xb1a4ba93b983b472429194a0b490b2902190ba40b398b19842b7a396b986b274b983b283b0839083b65386918291429180914091b051a031b490321063a9b698b398a396b196b986b0a5ba93b9838163b65394a1a391a091326150616031219063b8b398ba96a596a196ba86b986b695b983b083b6538691639195619261))).map Grid.toRows)
private def box27928_8_gram9_run0 : Option (Grid 12) := box27928_8_gram9_run0Rows.map Grid.ofRows
private theorem box27928_8_gram9_run0_eq : (box27928_8_gram8_left.bind (run row27928Orientation.signs 32 0xb1a4ba93b983b472429194a0b490b2902190ba40b398b19842b7a396b986b274b983b283b0839083b65386918291429180914091b051a031b490321063a9b698b398a396b196b986b0a5ba93b9838163b65394a1a391a091326150616031219063b8b398ba96a596a196ba86b986b695b983b083b6538691639195619261)) = box27928_8_gram9_run0 := by decide +kernel

private def box27928_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram9_run0.bind (run row27928Orientation.signs 31 0xb1a4ba93b983b472429194a0b490b2902190ba40b398b19842b7a396b986b274b983b283b0839083b65386918291429180914091b051a031b490321063a9))).map Grid.toRows)
private def box27928_8_gram9_run32 : Option (Grid 12) := box27928_8_gram9_run32Rows.map Grid.ofRows
private theorem box27928_8_gram9_run32_eq : (box27928_8_gram9_run0.bind (run row27928Orientation.signs 31 0xb1a4ba93b983b472429194a0b490b2902190ba40b398b19842b7a396b986b274b983b283b0839083b65386918291429180914091b051a031b490321063a9)) = box27928_8_gram9_run32 := by decide +kernel

private theorem box27928_8_gram9_run : box27928_8_gram8_left.bind (run row27928Orientation.signs 63 0xb1a4ba93b983b472429194a0b490b2902190ba40b398b19842b7a396b986b274b983b283b0839083b65386918291429180914091b051a031b490321063a9b698b398a396b196b986b0a5ba93b9838163b65394a1a391a091326150616031219063b8b398ba96a596a196ba86b986b695b983b083b6538691639195619261) = box27928_8_gram9_run32 :=
  run_from_eq row27928Orientation.signs 32 31 0xb1a4ba93b983b472429194a0b490b2902190ba40b398b19842b7a396b986b274b983b283b0839083b65386918291429180914091b051a031b490321063a9b698b398a396b196b986b0a5ba93b9838163b65394a1a391a091326150616031219063b8b398ba96a596a196ba86b986b695b983b083b6538691639195619261 box27928_8_gram9_run0_eq (box27928_8_gram9_run32_eq)

def box27928_8_gram9 : Tree 12 := .close 63 0xb1a4ba93b983b472429194a0b490b2902190ba40b398b19842b7a396b986b274b983b283b0839083b65386918291429180914091b051a031b490321063a9b698b398a396b196b986b0a5ba93b9838163b65394a1a391a091326150616031219063b8b398ba96a596a196ba86b986b695b983b083b6538691639195619261
private theorem box27928_8_gram9_checked : box27928_8_gram9.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box27928_8_gram9_run (by decide +kernel)

private def box27928_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram8_right.bind (run row27928Orientation.signs 28 0xb398b986b186b983b698b398b986b983b698b398b983b398b986b698b983608394a1a03163b8b398a196b986b695b165b983869160919561))).map Grid.toRows)
private def box27928_8_gram10_run0 : Option (Grid 12) := box27928_8_gram10_run0Rows.map Grid.ofRows
private theorem box27928_8_gram10_run0_eq : (box27928_8_gram8_right.bind (run row27928Orientation.signs 28 0xb398b986b186b983b698b398b986b983b698b398b983b398b986b698b983608394a1a03163b8b398a196b986b695b165b983869160919561)) = box27928_8_gram10_run0 := by decide +kernel

private theorem box27928_8_gram10_run : box27928_8_gram8_right.bind (run row27928Orientation.signs 28 0xb398b986b186b983b698b398b986b983b698b398b983b398b986b698b983608394a1a03163b8b398a196b986b695b165b983869160919561) = box27928_8_gram10_run0 :=
  box27928_8_gram10_run0_eq

private def box27928_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram10_run0 0 0 1 9 (37668336074915) false).map Grid.toRows)
private def box27928_8_gram10_left : Option (Grid 12) := box27928_8_gram10_leftRows.map Grid.ofRows
private theorem box27928_8_gram10_left_eq : splitChild? row27928Orientation.signs box27928_8_gram10_run0 0 0 1 9 (37668336074915) false = box27928_8_gram10_left := by decide +kernel

private def box27928_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram10_run0 0 0 1 9 (37668336074915) true).map Grid.toRows)
private def box27928_8_gram10_right : Option (Grid 12) := box27928_8_gram10_rightRows.map Grid.ofRows
private theorem box27928_8_gram10_right_eq : splitChild? row27928Orientation.signs box27928_8_gram10_run0 0 0 1 9 (37668336074915) true = box27928_8_gram10_right := by decide +kernel

private def box27928_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram10_left.bind (run row27928Orientation.signs 26 0x642042b7b4916491b29142914091603194a0b490219063b8b198b986b186b695b9658193b983b0838691a09140919561b0619031))).map Grid.toRows)
private def box27928_8_gram11_run0 : Option (Grid 12) := box27928_8_gram11_run0Rows.map Grid.ofRows
private theorem box27928_8_gram11_run0_eq : (box27928_8_gram10_left.bind (run row27928Orientation.signs 26 0x642042b7b4916491b29142914091603194a0b490219063b8b198b986b186b695b9658193b983b0838691a09140919561b0619031)) = box27928_8_gram11_run0 := by decide +kernel

private theorem box27928_8_gram11_run : box27928_8_gram10_left.bind (run row27928Orientation.signs 26 0x642042b7b4916491b29142914091603194a0b490219063b8b198b986b186b695b9658193b983b0838691a09140919561b0619031) = box27928_8_gram11_run0 :=
  box27928_8_gram11_run0_eq

def box27928_8_gram11 : Tree 12 := .close 26 0x642042b7b4916491b29142914091603194a0b490219063b8b198b986b186b695b9658193b983b0838691a09140919561b0619031
private theorem box27928_8_gram11_checked : box27928_8_gram11.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27928_8_gram11_run (by decide +kernel)

private def box27928_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram10_right.bind (run row27928Orientation.signs 32 0xb043b472b072706276426042b491649143914291b091409194219420b39842b7b986b186b695b274b983b2838691b491829142913291926194a0b4902190b398b986b186b6958193b983b08394a18691a091809140919561b0619031))).map Grid.toRows)
private def box27928_8_gram12_run0 : Option (Grid 12) := box27928_8_gram12_run0Rows.map Grid.ofRows
private theorem box27928_8_gram12_run0_eq : (box27928_8_gram10_right.bind (run row27928Orientation.signs 32 0xb043b472b072706276426042b491649143914291b091409194219420b39842b7b986b186b695b274b983b2838691b491829142913291926194a0b4902190b398b986b186b6958193b983b08394a18691a091809140919561b0619031)) = box27928_8_gram12_run0 := by decide +kernel

private def box27928_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram12_run0.bind (run row27928Orientation.signs 14 0xb043b472b072706276426042b491649143914291b091409194219420))).map Grid.toRows)
private def box27928_8_gram12_run32 : Option (Grid 12) := box27928_8_gram12_run32Rows.map Grid.ofRows
private theorem box27928_8_gram12_run32_eq : (box27928_8_gram12_run0.bind (run row27928Orientation.signs 14 0xb043b472b072706276426042b491649143914291b091409194219420)) = box27928_8_gram12_run32 := by decide +kernel

private theorem box27928_8_gram12_run : box27928_8_gram10_right.bind (run row27928Orientation.signs 46 0xb043b472b072706276426042b491649143914291b091409194219420b39842b7b986b186b695b274b983b2838691b491829142913291926194a0b4902190b398b986b186b6958193b983b08394a18691a091809140919561b0619031) = box27928_8_gram12_run32 :=
  run_from_eq row27928Orientation.signs 32 14 0xb043b472b072706276426042b491649143914291b091409194219420b39842b7b986b186b695b274b983b2838691b491829142913291926194a0b4902190b398b986b186b6958193b983b08394a18691a091809140919561b0619031 box27928_8_gram12_run0_eq (box27928_8_gram12_run32_eq)

def box27928_8_gram12 : Tree 12 := .close 46 0xb043b472b072706276426042b491649143914291b091409194219420b39842b7b986b186b695b274b983b2838691b491829142913291926194a0b4902190b398b986b186b6958193b983b08394a18691a091809140919561b0619031
private theorem box27928_8_gram12_checked : box27928_8_gram12.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram12_run (by decide +kernel)

def box27928_8_gram10 : Tree 12 := .split 28 0xb398b986b186b983b698b398b986b983b698b398b983b398b986b698b983608394a1a03163b8b398a196b986b695b165b983869160919561 1 9 (37668336074915) box27928_8_gram11 box27928_8_gram12
private theorem box27928_8_gram10_checked : box27928_8_gram10.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box27928_8_gram10_run box27928_8_gram10_left_eq box27928_8_gram10_right_eq box27928_8_gram11_checked box27928_8_gram12_checked

def box27928_8_gram8 : Tree 12 := .split 59 0xb398b986b983908380919521b698b398b986b9839083809152612190b698b398b986b98390838091b698b398b986b98390838091b698b398b986b98390838091b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b9838691b398b98681938691 1 6 (74641416474483) box27928_8_gram9 box27928_8_gram10
private theorem box27928_8_gram8_checked : box27928_8_gram8.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box27928_8_gram8_run box27928_8_gram8_left_eq box27928_8_gram8_right_eq box27928_8_gram9_checked box27928_8_gram10_checked

private def box27928_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram7_right.bind (run row27928Orientation.signs 12 0xa06294a1a291809195212190a19681936091526190312190))).map Grid.toRows)
private def box27928_8_gram13_run0 : Option (Grid 12) := box27928_8_gram13_run0Rows.map Grid.ofRows
private theorem box27928_8_gram13_run0_eq : (box27928_8_gram7_right.bind (run row27928Orientation.signs 12 0xa06294a1a291809195212190a19681936091526190312190)) = box27928_8_gram13_run0 := by decide +kernel

private theorem box27928_8_gram13_run : box27928_8_gram7_right.bind (run row27928Orientation.signs 12 0xa06294a1a291809195212190a19681936091526190312190) = box27928_8_gram13_run0 :=
  box27928_8_gram13_run0_eq

private def box27928_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram13_run0 0 0 1 6 (74641416474483) false).map Grid.toRows)
private def box27928_8_gram13_left : Option (Grid 12) := box27928_8_gram13_leftRows.map Grid.ofRows
private theorem box27928_8_gram13_left_eq : splitChild? row27928Orientation.signs box27928_8_gram13_run0 0 0 1 6 (74641416474483) false = box27928_8_gram13_left := by decide +kernel

private def box27928_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram13_run0 0 0 1 6 (74641416474483) true).map Grid.toRows)
private def box27928_8_gram13_right : Option (Grid 12) := box27928_8_gram13_rightRows.map Grid.ofRows
private theorem box27928_8_gram13_right_eq : splitChild? row27928Orientation.signs box27928_8_gram13_run0 0 0 1 6 (74641416474483) true = box27928_8_gram13_right := by decide +kernel

private def box27928_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram13_left.bind (run row27928Orientation.signs 32 0xb398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983b398b986b6858493b983a062439140918561506194a0b398a296a196b986a0628691a0916091956192616031))).map Grid.toRows)
private def box27928_8_gram14_run0 : Option (Grid 12) := box27928_8_gram14_run0Rows.map Grid.ofRows
private theorem box27928_8_gram14_run0_eq : (box27928_8_gram13_left.bind (run row27928Orientation.signs 32 0xb398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983b398b986b6858493b983a062439140918561506194a0b398a296a196b986a0628691a0916091956192616031)) = box27928_8_gram14_run0 := by decide +kernel

private def box27928_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram14_run0.bind (run row27928Orientation.signs 12 0xb398b986b695b983409194a0b398b986b695b983409194a0))).map Grid.toRows)
private def box27928_8_gram14_run32 : Option (Grid 12) := box27928_8_gram14_run32Rows.map Grid.ofRows
private theorem box27928_8_gram14_run32_eq : (box27928_8_gram14_run0.bind (run row27928Orientation.signs 12 0xb398b986b695b983409194a0b398b986b695b983409194a0)) = box27928_8_gram14_run32 := by decide +kernel

private theorem box27928_8_gram14_run : box27928_8_gram13_left.bind (run row27928Orientation.signs 44 0xb398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983b398b986b6858493b983a062439140918561506194a0b398a296a196b986a0628691a0916091956192616031) = box27928_8_gram14_run32 :=
  run_from_eq row27928Orientation.signs 32 12 0xb398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983b398b986b6858493b983a062439140918561506194a0b398a296a196b986a0628691a0916091956192616031 box27928_8_gram14_run0_eq (box27928_8_gram14_run32_eq)

private def box27928_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram14_run32 0 0 1 9 (59896529028901) false).map Grid.toRows)
private def box27928_8_gram14_left : Option (Grid 12) := box27928_8_gram14_leftRows.map Grid.ofRows
private theorem box27928_8_gram14_left_eq : splitChild? row27928Orientation.signs box27928_8_gram14_run32 0 0 1 9 (59896529028901) false = box27928_8_gram14_left := by decide +kernel

private def box27928_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram14_run32 0 0 1 9 (59896529028901) true).map Grid.toRows)
private def box27928_8_gram14_right : Option (Grid 12) := box27928_8_gram14_rightRows.map Grid.ofRows
private theorem box27928_8_gram14_right_eq : splitChild? row27928Orientation.signs box27928_8_gram14_run32 0 0 1 9 (59896529028901) true = box27928_8_gram14_right := by decide +kernel

private def box27928_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram14_left.bind (run row27928Orientation.signs 32 0xb3727342439142913291b2902190b940924032409420b39842b7b986b486b6957364b983b283b0839083738276428691849164914391829142913291809140919261b051734194a021907140b398b986b186b6958193b983869163914391a091409195619261903194a02190))).map Grid.toRows)
private def box27928_8_gram15_run0 : Option (Grid 12) := box27928_8_gram15_run0Rows.map Grid.ofRows
private theorem box27928_8_gram15_run0_eq : (box27928_8_gram14_left.bind (run row27928Orientation.signs 32 0xb3727342439142913291b2902190b940924032409420b39842b7b986b486b6957364b983b283b0839083738276428691849164914391829142913291809140919261b051734194a021907140b398b986b186b6958193b983869163914391a091409195619261903194a02190)) = box27928_8_gram15_run0 := by decide +kernel

private def box27928_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram15_run0.bind (run row27928Orientation.signs 22 0xb3727342439142913291b2902190b940924032409420b39842b7b986b486b6957364b983b283b08390837382))).map Grid.toRows)
private def box27928_8_gram15_run32 : Option (Grid 12) := box27928_8_gram15_run32Rows.map Grid.ofRows
private theorem box27928_8_gram15_run32_eq : (box27928_8_gram15_run0.bind (run row27928Orientation.signs 22 0xb3727342439142913291b2902190b940924032409420b39842b7b986b486b6957364b983b283b08390837382)) = box27928_8_gram15_run32 := by decide +kernel

private theorem box27928_8_gram15_run : box27928_8_gram14_left.bind (run row27928Orientation.signs 54 0xb3727342439142913291b2902190b940924032409420b39842b7b986b486b6957364b983b283b0839083738276428691849164914391829142913291809140919261b051734194a021907140b398b986b186b6958193b983869163914391a091409195619261903194a02190) = box27928_8_gram15_run32 :=
  run_from_eq row27928Orientation.signs 32 22 0xb3727342439142913291b2902190b940924032409420b39842b7b986b486b6957364b983b283b0839083738276428691849164914391829142913291809140919261b051734194a021907140b398b986b186b6958193b983869163914391a091409195619261903194a02190 box27928_8_gram15_run0_eq (box27928_8_gram15_run32_eq)

def box27928_8_gram15 : Tree 12 := .close 54 0xb3727342439142913291b2902190b940924032409420b39842b7b986b486b6957364b983b283b0839083738276428691849164914391829142913291809140919261b051734194a021907140b398b986b186b6958193b983869163914391a091409195619261903194a02190
private theorem box27928_8_gram15_checked : box27928_8_gram15.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box27928_8_gram15_run (by decide +kernel)

private def box27928_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram14_right.bind (run row27928Orientation.signs 32 0x84728742873284919420321042b7b486b6957364b983b2838472764286918491649143918291429140919261326194a021907320b986b386b6958193869163913291a0914091956192619031))).map Grid.toRows)
private def box27928_8_gram16_run0 : Option (Grid 12) := box27928_8_gram16_run0Rows.map Grid.ofRows
private theorem box27928_8_gram16_run0_eq : (box27928_8_gram14_right.bind (run row27928Orientation.signs 32 0x84728742873284919420321042b7b486b6957364b983b2838472764286918491649143918291429140919261326194a021907320b986b386b6958193869163913291a0914091956192619031)) = box27928_8_gram16_run0 := by decide +kernel

private def box27928_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram16_run0.bind (run row27928Orientation.signs 6 0x847287428732849194203210))).map Grid.toRows)
private def box27928_8_gram16_run32 : Option (Grid 12) := box27928_8_gram16_run32Rows.map Grid.ofRows
private theorem box27928_8_gram16_run32_eq : (box27928_8_gram16_run0.bind (run row27928Orientation.signs 6 0x847287428732849194203210)) = box27928_8_gram16_run32 := by decide +kernel

private theorem box27928_8_gram16_run : box27928_8_gram14_right.bind (run row27928Orientation.signs 38 0x84728742873284919420321042b7b486b6957364b983b2838472764286918491649143918291429140919261326194a021907320b986b386b6958193869163913291a0914091956192619031) = box27928_8_gram16_run32 :=
  run_from_eq row27928Orientation.signs 32 6 0x84728742873284919420321042b7b486b6957364b983b2838472764286918491649143918291429140919261326194a021907320b986b386b6958193869163913291a0914091956192619031 box27928_8_gram16_run0_eq (box27928_8_gram16_run32_eq)

def box27928_8_gram16 : Tree 12 := .close 38 0x84728742873284919420321042b7b486b6957364b983b2838472764286918491649143918291429140919261326194a021907320b986b386b6958193869163913291a0914091956192619031
private theorem box27928_8_gram16_checked : box27928_8_gram16.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram16_run (by decide +kernel)

def box27928_8_gram14 : Tree 12 := .split 44 0xb398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983b398b986b6858493b983a062439140918561506194a0b398a296a196b986a0628691a0916091956192616031 1 9 (59896529028901) box27928_8_gram15 box27928_8_gram16
private theorem box27928_8_gram14_checked : box27928_8_gram14.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box27928_8_gram14_run box27928_8_gram14_left_eq box27928_8_gram14_right_eq box27928_8_gram15_checked box27928_8_gram16_checked

private def box27928_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram13_right.bind (run row27928Orientation.signs 18 0x409194a08463a06264914391856194a0a296a06286916391a291a0916091926160318410))).map Grid.toRows)
private def box27928_8_gram17_run0 : Option (Grid 12) := box27928_8_gram17_run0Rows.map Grid.ofRows
private theorem box27928_8_gram17_run0_eq : (box27928_8_gram13_right.bind (run row27928Orientation.signs 18 0x409194a08463a06264914391856194a0a296a06286916391a291a0916091926160318410)) = box27928_8_gram17_run0 := by decide +kernel

private theorem box27928_8_gram17_run : box27928_8_gram13_right.bind (run row27928Orientation.signs 18 0x409194a08463a06264914391856194a0a296a06286916391a291a0916091926160318410) = box27928_8_gram17_run0 :=
  box27928_8_gram17_run0_eq

private def box27928_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram17_run0 0 0 1 9 (59896529028901) false).map Grid.toRows)
private def box27928_8_gram17_left : Option (Grid 12) := box27928_8_gram17_leftRows.map Grid.ofRows
private theorem box27928_8_gram17_left_eq : splitChild? row27928Orientation.signs box27928_8_gram17_run0 0 0 1 9 (59896529028901) false = box27928_8_gram17_left := by decide +kernel

private def box27928_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram17_run0 0 0 1 9 (59896529028901) true).map Grid.toRows)
private def box27928_8_gram17_right : Option (Grid 12) := box27928_8_gram17_rightRows.map Grid.ofRows
private theorem box27928_8_gram17_right_eq : splitChild? row27928Orientation.signs box27928_8_gram17_run0 0 0 1 9 (59896529028901) true = box27928_8_gram17_right := by decide +kernel

private def box27928_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram17_left.bind (run row27928Orientation.signs 28 0x42b7b486b685b283847286918491649182914291856192613261852194a02190b386b68581938563526386916391829132914091903194a0))).map Grid.toRows)
private def box27928_8_gram18_run0 : Option (Grid 12) := box27928_8_gram18_run0Rows.map Grid.ofRows
private theorem box27928_8_gram18_run0_eq : (box27928_8_gram17_left.bind (run row27928Orientation.signs 28 0x42b7b486b685b283847286918491649182914291856192613261852194a02190b386b68581938563526386916391829132914091903194a0)) = box27928_8_gram18_run0 := by decide +kernel

private theorem box27928_8_gram18_run : box27928_8_gram17_left.bind (run row27928Orientation.signs 28 0x42b7b486b685b283847286918491649182914291856192613261852194a02190b386b68581938563526386916391829132914091903194a0) = box27928_8_gram18_run0 :=
  box27928_8_gram18_run0_eq

def box27928_8_gram18 : Tree 12 := .close 28 0x42b7b486b685b283847286918491649182914291856192613261852194a02190b386b68581938563526386916391829132914091903194a0
private theorem box27928_8_gram18_checked : box27928_8_gram18.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box27928_8_gram18_run (by decide +kernel)

private def box27928_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram17_right.bind (run row27928Orientation.signs 26 0x82748472874287328491829142919261326194a02190736481937382736276426491639143918291429132914091903194a02190))).map Grid.toRows)
private def box27928_8_gram19_run0 : Option (Grid 12) := box27928_8_gram19_run0Rows.map Grid.ofRows
private theorem box27928_8_gram19_run0_eq : (box27928_8_gram17_right.bind (run row27928Orientation.signs 26 0x82748472874287328491829142919261326194a02190736481937382736276426491639143918291429132914091903194a02190)) = box27928_8_gram19_run0 := by decide +kernel

private theorem box27928_8_gram19_run : box27928_8_gram17_right.bind (run row27928Orientation.signs 26 0x82748472874287328491829142919261326194a02190736481937382736276426491639143918291429132914091903194a02190) = box27928_8_gram19_run0 :=
  box27928_8_gram19_run0_eq

def box27928_8_gram19 : Tree 12 := .close 26 0x82748472874287328491829142919261326194a02190736481937382736276426491639143918291429132914091903194a02190
private theorem box27928_8_gram19_checked : box27928_8_gram19.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box27928_8_gram19_run (by decide +kernel)

def box27928_8_gram17 : Tree 12 := .split 18 0x409194a08463a06264914391856194a0a296a06286916391a291a0916091926160318410 1 9 (59896529028901) box27928_8_gram18 box27928_8_gram19
private theorem box27928_8_gram17_checked : box27928_8_gram17.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box27928_8_gram17_run box27928_8_gram17_left_eq box27928_8_gram17_right_eq box27928_8_gram18_checked box27928_8_gram19_checked

def box27928_8_gram13 : Tree 12 := .split 12 0xa06294a1a291809195212190a19681936091526190312190 1 6 (74641416474483) box27928_8_gram14 box27928_8_gram17
private theorem box27928_8_gram13_checked : box27928_8_gram13.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box27928_8_gram13_run box27928_8_gram13_left_eq box27928_8_gram13_right_eq box27928_8_gram14_checked box27928_8_gram17_checked

def box27928_8_gram7 : Tree 12 := .split 0 0x0 1 9 (48782432551908) box27928_8_gram8 box27928_8_gram13
private theorem box27928_8_gram7_checked : box27928_8_gram7.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box27928_8_gram7_run box27928_8_gram7_left_eq box27928_8_gram7_right_eq box27928_8_gram8_checked box27928_8_gram13_checked

def box27928_8_gram3 : Tree 12 := .split 0 0x0 1 6 (57171289115686) box27928_8_gram4 box27928_8_gram7
theorem box27928_8_gram3_checked : box27928_8_gram3.checkToFrom row27928Orientation.signs (fun _ => false) box27928_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box27928_8_gram3_run box27928_8_gram3_left_eq box27928_8_gram3_right_eq box27928_8_gram4_checked box27928_8_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
