module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box09.Bounds

/-! # Gram checks for row 27928 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_9_gram3_run : box27928_9_gram2_left.bind (run row27928Orientation.signs 0 0x0) = box27928_9_gram2_left :=
  run_from_zero row27928Orientation.signs 0 box27928_9_gram2_left

private def box27928_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram2_left 0 0 1 6 (58186708594731) false).map Grid.toRows)
private def box27928_9_gram3_left : Option (Grid 12) := box27928_9_gram3_leftRows.map Grid.ofRows
private theorem box27928_9_gram3_left_eq : splitChild? row27928Orientation.signs box27928_9_gram2_left 0 0 1 6 (58186708594731) false = box27928_9_gram3_left := by decide +kernel

private def box27928_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram2_left 0 0 1 6 (58186708594731) true).map Grid.toRows)
private def box27928_9_gram3_right : Option (Grid 12) := box27928_9_gram3_rightRows.map Grid.ofRows
private theorem box27928_9_gram3_right_eq : splitChild? row27928Orientation.signs box27928_9_gram2_left 0 0 1 6 (58186708594731) true = box27928_9_gram3_right := by decide +kernel

private def box27928_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram3_left.bind (run row27928Orientation.signs 32 0xb698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b698b983b398b9838691b398b98681638691))).map Grid.toRows)
private def box27928_9_gram4_run0 : Option (Grid 12) := box27928_9_gram4_run0Rows.map Grid.ofRows
private theorem box27928_9_gram4_run0_eq : (box27928_9_gram3_left.bind (run row27928Orientation.signs 32 0xb698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b698b983b398b9838691b398b98681638691)) = box27928_9_gram4_run0 := by decide +kernel

private def box27928_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram4_run0.bind (run row27928Orientation.signs 6 0xb698b398b986b983b698b398))).map Grid.toRows)
private def box27928_9_gram4_run32 : Option (Grid 12) := box27928_9_gram4_run32Rows.map Grid.ofRows
private theorem box27928_9_gram4_run32_eq : (box27928_9_gram4_run0.bind (run row27928Orientation.signs 6 0xb698b398b986b983b698b398)) = box27928_9_gram4_run32 := by decide +kernel

private theorem box27928_9_gram4_run : box27928_9_gram3_left.bind (run row27928Orientation.signs 38 0xb698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b698b983b398b9838691b398b98681638691) = box27928_9_gram4_run32 :=
  run_from_eq row27928Orientation.signs 32 6 0xb698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b698b983b398b9838691b398b98681638691 box27928_9_gram4_run0_eq (box27928_9_gram4_run32_eq)

private def box27928_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram4_run32 0 0 1 9 (49567651904895) false).map Grid.toRows)
private def box27928_9_gram4_left : Option (Grid 12) := box27928_9_gram4_leftRows.map Grid.ofRows
private theorem box27928_9_gram4_left_eq : splitChild? row27928Orientation.signs box27928_9_gram4_run32 0 0 1 9 (49567651904895) false = box27928_9_gram4_left := by decide +kernel

private def box27928_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram4_run32 0 0 1 9 (49567651904895) true).map Grid.toRows)
private def box27928_9_gram4_right : Option (Grid 12) := box27928_9_gram4_rightRows.map Grid.ofRows
private theorem box27928_9_gram4_right_eq : splitChild? row27928Orientation.signs box27928_9_gram4_run32 0 0 1 9 (49567651904895) true = box27928_9_gram4_right := by decide +kernel

private def box27928_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram4_left.bind (run row27928Orientation.signs 3 0x619363b88691))).map Grid.toRows)
private def box27928_9_gram5_run0 : Option (Grid 12) := box27928_9_gram5_run0Rows.map Grid.ofRows
private theorem box27928_9_gram5_run0_eq : (box27928_9_gram4_left.bind (run row27928Orientation.signs 3 0x619363b88691)) = box27928_9_gram5_run0 := by decide +kernel

private theorem box27928_9_gram5_run : box27928_9_gram4_left.bind (run row27928Orientation.signs 3 0x619363b88691) = box27928_9_gram5_run0 :=
  box27928_9_gram5_run0_eq

def box27928_9_gram5 : Tree 12 := .close 3 0x619363b88691
private theorem box27928_9_gram5_checked : box27928_9_gram5.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box27928_9_gram5_run (by decide +kernel)

private def box27928_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram4_right.bind (run row27928Orientation.signs 32 0xb294b274b983b283b47242919421b490219092409420b39842b7b986b274b983b283908342918091409192618261326194a0b49021903210b698b39842b7b986b983b2839083a091809140919261b05194a0b49021903210b698b398b986b186b9839083a091809140919261826132615061b05194a0219063b8b698b398b986b186a086b983b0839083608394a18691a09180919261506160316021219063b8b698b398a196b9868193b9838691926190312190))).map Grid.toRows)
private def box27928_9_gram6_run0 : Option (Grid 12) := box27928_9_gram6_run0Rows.map Grid.ofRows
private theorem box27928_9_gram6_run0_eq : (box27928_9_gram4_right.bind (run row27928Orientation.signs 32 0xb294b274b983b283b47242919421b490219092409420b39842b7b986b274b983b283908342918091409192618261326194a0b49021903210b698b39842b7b986b983b2839083a091809140919261b05194a0b49021903210b698b398b986b186b9839083a091809140919261826132615061b05194a0219063b8b698b398b986b186a086b983b0839083608394a18691a09180919261506160316021219063b8b698b398a196b9868193b9838691926190312190)) = box27928_9_gram6_run0 := by decide +kernel

private def box27928_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram6_run0.bind (run row27928Orientation.signs 32 0xb294b274b983b283b47242919421b490219092409420b39842b7b986b274b983b283908342918091409192618261326194a0b49021903210b698b39842b7b986b983b2839083a091809140919261b05194a0b49021903210b698b398b986b186b9839083a091809140919261826132615061b051))).map Grid.toRows)
private def box27928_9_gram6_run32 : Option (Grid 12) := box27928_9_gram6_run32Rows.map Grid.ofRows
private theorem box27928_9_gram6_run32_eq : (box27928_9_gram6_run0.bind (run row27928Orientation.signs 32 0xb294b274b983b283b47242919421b490219092409420b39842b7b986b274b983b283908342918091409192618261326194a0b49021903210b698b39842b7b986b983b2839083a091809140919261b05194a0b49021903210b698b398b986b186b9839083a091809140919261826132615061b051)) = box27928_9_gram6_run32 := by decide +kernel

private def box27928_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram6_run32.bind (run row27928Orientation.signs 26 0xb294b274b983b283b47242919421b490219092409420b39842b7b986b274b983b283908342918091409192618261326194a0b490))).map Grid.toRows)
private def box27928_9_gram6_run64 : Option (Grid 12) := box27928_9_gram6_run64Rows.map Grid.ofRows
private theorem box27928_9_gram6_run64_eq : (box27928_9_gram6_run32.bind (run row27928Orientation.signs 26 0xb294b274b983b283b47242919421b490219092409420b39842b7b986b274b983b283908342918091409192618261326194a0b490)) = box27928_9_gram6_run64 := by decide +kernel

private theorem box27928_9_gram6_run : box27928_9_gram4_right.bind (run row27928Orientation.signs 90 0xb294b274b983b283b47242919421b490219092409420b39842b7b986b274b983b283908342918091409192618261326194a0b49021903210b698b39842b7b986b983b2839083a091809140919261b05194a0b49021903210b698b398b986b186b9839083a091809140919261826132615061b05194a0219063b8b698b398b986b186a086b983b0839083608394a18691a09180919261506160316021219063b8b698b398a196b9868193b9838691926190312190) = box27928_9_gram6_run64 :=
  run_from_eq row27928Orientation.signs 32 58 0xb294b274b983b283b47242919421b490219092409420b39842b7b986b274b983b283908342918091409192618261326194a0b49021903210b698b39842b7b986b983b2839083a091809140919261b05194a0b49021903210b698b398b986b186b9839083a091809140919261826132615061b05194a0219063b8b698b398b986b186a086b983b0839083608394a18691a09180919261506160316021219063b8b698b398a196b9868193b9838691926190312190 box27928_9_gram6_run0_eq (run_from_eq row27928Orientation.signs 32 26 0xb294b274b983b283b47242919421b490219092409420b39842b7b986b274b983b283908342918091409192618261326194a0b49021903210b698b39842b7b986b983b2839083a091809140919261b05194a0b49021903210b698b398b986b186b9839083a091809140919261826132615061b051 box27928_9_gram6_run32_eq (box27928_9_gram6_run64_eq))

def box27928_9_gram6 : Tree 12 := .close 90 0xb294b274b983b283b47242919421b490219092409420b39842b7b986b274b983b283908342918091409192618261326194a0b49021903210b698b39842b7b986b983b2839083a091809140919261b05194a0b49021903210b698b398b986b186b9839083a091809140919261826132615061b05194a0219063b8b698b398b986b186a086b983b0839083608394a18691a09180919261506160316021219063b8b698b398a196b9868193b9838691926190312190
private theorem box27928_9_gram6_checked : box27928_9_gram6.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box27928_9_gram6_run (by decide +kernel)

def box27928_9_gram4 : Tree 12 := .split 38 0xb698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b698b983b398b9838691b398b98681638691 1 9 (49567651904895) box27928_9_gram5 box27928_9_gram6
private theorem box27928_9_gram4_checked : box27928_9_gram4.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box27928_9_gram4_run box27928_9_gram4_left_eq box27928_9_gram4_right_eq box27928_9_gram5_checked box27928_9_gram6_checked

private theorem box27928_9_gram7_run : box27928_9_gram3_right.bind (run row27928Orientation.signs 0 0x0) = box27928_9_gram3_right :=
  run_from_zero row27928Orientation.signs 0 box27928_9_gram3_right

private def box27928_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram3_right 0 0 1 9 (49567651904895) false).map Grid.toRows)
private def box27928_9_gram7_left : Option (Grid 12) := box27928_9_gram7_leftRows.map Grid.ofRows
private theorem box27928_9_gram7_left_eq : splitChild? row27928Orientation.signs box27928_9_gram3_right 0 0 1 9 (49567651904895) false = box27928_9_gram7_left := by decide +kernel

private def box27928_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram3_right 0 0 1 9 (49567651904895) true).map Grid.toRows)
private def box27928_9_gram7_right : Option (Grid 12) := box27928_9_gram7_rightRows.map Grid.ofRows
private theorem box27928_9_gram7_right_eq : splitChild? row27928Orientation.signs box27928_9_gram3_right 0 0 1 9 (49567651904895) true = box27928_9_gram7_right := by decide +kernel

private def box27928_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram7_left.bind (run row27928Orientation.signs 25 0xb398b986b983908380919521b698b398b986b9839083809152612190b698b398b986b983b698b398b983b398b98686918193))).map Grid.toRows)
private def box27928_9_gram8_run0 : Option (Grid 12) := box27928_9_gram8_run0Rows.map Grid.ofRows
private theorem box27928_9_gram8_run0_eq : (box27928_9_gram7_left.bind (run row27928Orientation.signs 25 0xb398b986b983908380919521b698b398b986b9839083809152612190b698b398b986b983b698b398b983b398b98686918193)) = box27928_9_gram8_run0 := by decide +kernel

private theorem box27928_9_gram8_run : box27928_9_gram7_left.bind (run row27928Orientation.signs 25 0xb398b986b983908380919521b698b398b986b9839083809152612190b698b398b986b983b698b398b983b398b98686918193) = box27928_9_gram8_run0 :=
  box27928_9_gram8_run0_eq

private def box27928_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram8_run0 0 0 1 6 (75621359461139) false).map Grid.toRows)
private def box27928_9_gram8_left : Option (Grid 12) := box27928_9_gram8_leftRows.map Grid.ofRows
private theorem box27928_9_gram8_left_eq : splitChild? row27928Orientation.signs box27928_9_gram8_run0 0 0 1 6 (75621359461139) false = box27928_9_gram8_left := by decide +kernel

private def box27928_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram8_run0 0 0 1 6 (75621359461139) true).map Grid.toRows)
private def box27928_9_gram8_right : Option (Grid 12) := box27928_9_gram8_rightRows.map Grid.ofRows
private theorem box27928_9_gram8_right_eq : splitChild? row27928Orientation.signs box27928_9_gram8_run0 0 0 1 6 (75621359461139) true = box27928_9_gram8_right := by decide +kernel

private def box27928_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram8_left.bind (run row27928Orientation.signs 32 0x94212190942042b7b490b290b986b983b0839083b653869180914091b051b398b986b186b9838163b65394a15061603163b8b398a196b986b695b983b953869195619261))).map Grid.toRows)
private def box27928_9_gram9_run0 : Option (Grid 12) := box27928_9_gram9_run0Rows.map Grid.ofRows
private theorem box27928_9_gram9_run0_eq : (box27928_9_gram8_left.bind (run row27928Orientation.signs 32 0x94212190942042b7b490b290b986b983b0839083b653869180914091b051b398b986b186b9838163b65394a15061603163b8b398a196b986b695b983b953869195619261)) = box27928_9_gram9_run0 := by decide +kernel

private def box27928_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram9_run0.bind (run row27928Orientation.signs 2 0x94212190))).map Grid.toRows)
private def box27928_9_gram9_run32 : Option (Grid 12) := box27928_9_gram9_run32Rows.map Grid.ofRows
private theorem box27928_9_gram9_run32_eq : (box27928_9_gram9_run0.bind (run row27928Orientation.signs 2 0x94212190)) = box27928_9_gram9_run32 := by decide +kernel

private theorem box27928_9_gram9_run : box27928_9_gram8_left.bind (run row27928Orientation.signs 34 0x94212190942042b7b490b290b986b983b0839083b653869180914091b051b398b986b186b9838163b65394a15061603163b8b398a196b986b695b983b953869195619261) = box27928_9_gram9_run32 :=
  run_from_eq row27928Orientation.signs 32 2 0x94212190942042b7b490b290b986b983b0839083b653869180914091b051b398b986b186b9838163b65394a15061603163b8b398a196b986b695b983b953869195619261 box27928_9_gram9_run0_eq (box27928_9_gram9_run32_eq)

def box27928_9_gram9 : Tree 12 := .close 34 0x94212190942042b7b490b290b986b983b0839083b653869180914091b051b398b986b186b9838163b65394a15061603163b8b398a196b986b695b983b953869195619261
private theorem box27928_9_gram9_checked : box27928_9_gram9.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box27928_9_gram9_run (by decide +kernel)

private def box27928_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram8_right.bind (run row27928Orientation.signs 32 0xb398b986b186b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b695b983b398b986b695b983b398b986b98394a1a031b398a196b695b165b95386919561))).map Grid.toRows)
private def box27928_9_gram10_run0 : Option (Grid 12) := box27928_9_gram10_run0Rows.map Grid.ofRows
private theorem box27928_9_gram10_run0_eq : (box27928_9_gram8_right.bind (run row27928Orientation.signs 32 0xb398b986b186b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b695b983b398b986b695b983b398b986b98394a1a031b398a196b695b165b95386919561)) = box27928_9_gram10_run0 := by decide +kernel

private def box27928_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram10_run0.bind (run row27928Orientation.signs 19 0xb398b986b186b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986))).map Grid.toRows)
private def box27928_9_gram10_run32 : Option (Grid 12) := box27928_9_gram10_run32Rows.map Grid.ofRows
private theorem box27928_9_gram10_run32_eq : (box27928_9_gram10_run0.bind (run row27928Orientation.signs 19 0xb398b986b186b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986)) = box27928_9_gram10_run32 := by decide +kernel

private theorem box27928_9_gram10_run : box27928_9_gram8_right.bind (run row27928Orientation.signs 51 0xb398b986b186b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b695b983b398b986b695b983b398b986b98394a1a031b398a196b695b165b95386919561) = box27928_9_gram10_run32 :=
  run_from_eq row27928Orientation.signs 32 19 0xb398b986b186b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b695b983b398b986b695b983b398b986b98394a1a031b398a196b695b165b95386919561 box27928_9_gram10_run0_eq (box27928_9_gram10_run32_eq)

private def box27928_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram10_run32 0 0 1 9 (38571273928495) false).map Grid.toRows)
private def box27928_9_gram10_left : Option (Grid 12) := box27928_9_gram10_leftRows.map Grid.ofRows
private theorem box27928_9_gram10_left_eq : splitChild? row27928Orientation.signs box27928_9_gram10_run32 0 0 1 9 (38571273928495) false = box27928_9_gram10_left := by decide +kernel

private def box27928_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram10_run32 0 0 1 9 (38571273928495) true).map Grid.toRows)
private def box27928_9_gram10_right : Option (Grid 12) := box27928_9_gram10_rightRows.map Grid.ofRows
private theorem box27928_9_gram10_right_eq : splitChild? row27928Orientation.signs box27928_9_gram10_run32 0 0 1 9 (38571273928495) true = box27928_9_gram10_right := by decide +kernel

private def box27928_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram10_left.bind (run row27928Orientation.signs 32 0xb472b491b2914291b19842b7b196b986b274b98394a1b6918691b491b291429194a0b4902190b398b198a196b986b186b6958193b083b953b65386916391a09140919561b0619031))).map Grid.toRows)
private def box27928_9_gram11_run0 : Option (Grid 12) := box27928_9_gram11_run0Rows.map Grid.ofRows
private theorem box27928_9_gram11_run0_eq : (box27928_9_gram10_left.bind (run row27928Orientation.signs 32 0xb472b491b2914291b19842b7b196b986b274b98394a1b6918691b491b291429194a0b4902190b398b198a196b986b186b6958193b083b953b65386916391a09140919561b0619031)) = box27928_9_gram11_run0 := by decide +kernel

private def box27928_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram11_run0.bind (run row27928Orientation.signs 4 0xb472b491b2914291))).map Grid.toRows)
private def box27928_9_gram11_run32 : Option (Grid 12) := box27928_9_gram11_run32Rows.map Grid.ofRows
private theorem box27928_9_gram11_run32_eq : (box27928_9_gram11_run0.bind (run row27928Orientation.signs 4 0xb472b491b2914291)) = box27928_9_gram11_run32 := by decide +kernel

private theorem box27928_9_gram11_run : box27928_9_gram10_left.bind (run row27928Orientation.signs 36 0xb472b491b2914291b19842b7b196b986b274b98394a1b6918691b491b291429194a0b4902190b398b198a196b986b186b6958193b083b953b65386916391a09140919561b0619031) = box27928_9_gram11_run32 :=
  run_from_eq row27928Orientation.signs 32 4 0xb472b491b2914291b19842b7b196b986b274b98394a1b6918691b491b291429194a0b4902190b398b198a196b986b186b6958193b083b953b65386916391a09140919561b0619031 box27928_9_gram11_run0_eq (box27928_9_gram11_run32_eq)

def box27928_9_gram11 : Tree 12 := .close 36 0xb472b491b2914291b19842b7b196b986b274b98394a1b6918691b491b291429194a0b4902190b398b198a196b986b186b6958193b083b953b65386916391a09140919561b0619031
private theorem box27928_9_gram11_checked : box27928_9_gram11.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box27928_9_gram11_run (by decide +kernel)

private def box27928_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram10_right.bind (run row27928Orientation.signs 32 0x942042b7b2838291329140919261b4902190b398b986b695b983b083908394a1869180914091b06194a0b398a196b986b186b6958193b983608386916391a09180916091409195619031))).map Grid.toRows)
private def box27928_9_gram12_run0 : Option (Grid 12) := box27928_9_gram12_run0Rows.map Grid.ofRows
private theorem box27928_9_gram12_run0_eq : (box27928_9_gram10_right.bind (run row27928Orientation.signs 32 0x942042b7b2838291329140919261b4902190b398b986b695b983b083908394a1869180914091b06194a0b398a196b986b186b6958193b983608386916391a09180916091409195619031)) = box27928_9_gram12_run0 := by decide +kernel

private def box27928_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram12_run0.bind (run row27928Orientation.signs 5 0x942042b7b28382913291))).map Grid.toRows)
private def box27928_9_gram12_run32 : Option (Grid 12) := box27928_9_gram12_run32Rows.map Grid.ofRows
private theorem box27928_9_gram12_run32_eq : (box27928_9_gram12_run0.bind (run row27928Orientation.signs 5 0x942042b7b28382913291)) = box27928_9_gram12_run32 := by decide +kernel

private theorem box27928_9_gram12_run : box27928_9_gram10_right.bind (run row27928Orientation.signs 37 0x942042b7b2838291329140919261b4902190b398b986b695b983b083908394a1869180914091b06194a0b398a196b986b186b6958193b983608386916391a09180916091409195619031) = box27928_9_gram12_run32 :=
  run_from_eq row27928Orientation.signs 32 5 0x942042b7b2838291329140919261b4902190b398b986b695b983b083908394a1869180914091b06194a0b398a196b986b186b6958193b983608386916391a09180916091409195619031 box27928_9_gram12_run0_eq (box27928_9_gram12_run32_eq)

def box27928_9_gram12 : Tree 12 := .close 37 0x942042b7b2838291329140919261b4902190b398b986b695b983b083908394a1869180914091b06194a0b398a196b986b186b6958193b983608386916391a09180916091409195619031
private theorem box27928_9_gram12_checked : box27928_9_gram12.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box27928_9_gram12_run (by decide +kernel)

def box27928_9_gram10 : Tree 12 := .split 51 0xb398b986b186b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b695b983b398b986b695b983b398b986b98394a1a031b398a196b695b165b95386919561 1 9 (38571273928495) box27928_9_gram11 box27928_9_gram12
private theorem box27928_9_gram10_checked : box27928_9_gram10.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box27928_9_gram10_run box27928_9_gram10_left_eq box27928_9_gram10_right_eq box27928_9_gram11_checked box27928_9_gram12_checked

def box27928_9_gram8 : Tree 12 := .split 25 0xb398b986b983908380919521b698b398b986b9839083809152612190b698b398b986b983b698b398b983b398b98686918193 1 6 (75621359461139) box27928_9_gram9 box27928_9_gram10
private theorem box27928_9_gram8_checked : box27928_9_gram8.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box27928_9_gram8_run box27928_9_gram8_left_eq box27928_9_gram8_right_eq box27928_9_gram9_checked box27928_9_gram10_checked

private def box27928_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram7_right.bind (run row27928Orientation.signs 8 0x9083a291809152612190a19681939031))).map Grid.toRows)
private def box27928_9_gram13_run0 : Option (Grid 12) := box27928_9_gram13_run0Rows.map Grid.ofRows
private theorem box27928_9_gram13_run0_eq : (box27928_9_gram7_right.bind (run row27928Orientation.signs 8 0x9083a291809152612190a19681939031)) = box27928_9_gram13_run0 := by decide +kernel

private theorem box27928_9_gram13_run : box27928_9_gram7_right.bind (run row27928Orientation.signs 8 0x9083a291809152612190a19681939031) = box27928_9_gram13_run0 :=
  box27928_9_gram13_run0_eq

private def box27928_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram13_run0 0 0 1 6 (75621359461139) false).map Grid.toRows)
private def box27928_9_gram13_left : Option (Grid 12) := box27928_9_gram13_leftRows.map Grid.ofRows
private theorem box27928_9_gram13_left_eq : splitChild? row27928Orientation.signs box27928_9_gram13_run0 0 0 1 6 (75621359461139) false = box27928_9_gram13_left := by decide +kernel

private def box27928_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram13_run0 0 0 1 6 (75621359461139) true).map Grid.toRows)
private def box27928_9_gram13_right : Option (Grid 12) := box27928_9_gram13_rightRows.map Grid.ofRows
private theorem box27928_9_gram13_right_eq : splitChild? row27928Orientation.signs box27928_9_gram13_run0 0 0 1 6 (75621359461139) true = box27928_9_gram13_right := by decide +kernel

private def box27928_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram13_left.bind (run row27928Orientation.signs 32 0xb398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b9834091b398b986b695b983b398b98384a9b398b986b685b983a06294a18561b398a296a196b9868691609195619261603195212190))).map Grid.toRows)
private def box27928_9_gram14_run0 : Option (Grid 12) := box27928_9_gram14_run0Rows.map Grid.ofRows
private theorem box27928_9_gram14_run0_eq : (box27928_9_gram13_left.bind (run row27928Orientation.signs 32 0xb398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b9834091b398b986b695b983b398b98384a9b398b986b685b983a06294a18561b398a296a196b9868691609195619261603195212190)) = box27928_9_gram14_run0 := by decide +kernel

private def box27928_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram14_run0.bind (run row27928Orientation.signs 28 0xb398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983))).map Grid.toRows)
private def box27928_9_gram14_run32 : Option (Grid 12) := box27928_9_gram14_run32Rows.map Grid.ofRows
private theorem box27928_9_gram14_run32_eq : (box27928_9_gram14_run0.bind (run row27928Orientation.signs 28 0xb398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983)) = box27928_9_gram14_run32 := by decide +kernel

private theorem box27928_9_gram14_run : box27928_9_gram13_left.bind (run row27928Orientation.signs 60 0xb398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b9834091b398b986b695b983b398b98384a9b398b986b685b983a06294a18561b398a296a196b9868691609195619261603195212190) = box27928_9_gram14_run32 :=
  run_from_eq row27928Orientation.signs 32 28 0xb398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b9834091b398b986b695b983b398b98384a9b398b986b685b983a06294a18561b398a296a196b9868691609195619261603195212190 box27928_9_gram14_run0_eq (box27928_9_gram14_run32_eq)

private def box27928_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram14_run32 0 0 1 9 (60564029881295) false).map Grid.toRows)
private def box27928_9_gram14_left : Option (Grid 12) := box27928_9_gram14_leftRows.map Grid.ofRows
private theorem box27928_9_gram14_left_eq : splitChild? row27928Orientation.signs box27928_9_gram14_run32 0 0 1 9 (60564029881295) false = box27928_9_gram14_left := by decide +kernel

private def box27928_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram14_run32 0 0 1 9 (60564029881295) true).map Grid.toRows)
private def box27928_9_gram14_right : Option (Grid 12) := box27928_9_gram14_rightRows.map Grid.ofRows
private theorem box27928_9_gram14_right_eq : splitChild? row27928Orientation.signs box27928_9_gram14_run32 0 0 1 9 (60564029881295) true = box27928_9_gram14_right := by decide +kernel

private def box27928_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram14_left.bind (run row27928Orientation.signs 25 0x42b7b2838291429132919261b490b0a5b983b083506194a02190b398ba96a596ba86b986b6958691a0916091409195619031))).map Grid.toRows)
private def box27928_9_gram15_run0 : Option (Grid 12) := box27928_9_gram15_run0Rows.map Grid.ofRows
private theorem box27928_9_gram15_run0_eq : (box27928_9_gram14_left.bind (run row27928Orientation.signs 25 0x42b7b2838291429132919261b490b0a5b983b083506194a02190b398ba96a596ba86b986b6958691a0916091409195619031)) = box27928_9_gram15_run0 := by decide +kernel

private theorem box27928_9_gram15_run : box27928_9_gram14_left.bind (run row27928Orientation.signs 25 0x42b7b2838291429132919261b490b0a5b983b083506194a02190b398ba96a596ba86b986b6958691a0916091409195619031) = box27928_9_gram15_run0 :=
  box27928_9_gram15_run0_eq

def box27928_9_gram15 : Tree 12 := .close 25 0x42b7b2838291429132919261b490b0a5b983b083506194a02190b398ba96a596ba86b986b6958691a0916091409195619031
private theorem box27928_9_gram15_checked : box27928_9_gram15.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box27928_9_gram15_run (by decide +kernel)

private def box27928_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram14_right.bind (run row27928Orientation.signs 32 0x8274847287428732849182914291826194a0219042b7b486b6957364b983b28373828472a06276428691849164914391829142913291a091409192613261734194a021907140a296a196b986b386b6958193b983a062869163914391a2916091409195619261903194a02190))).map Grid.toRows)
private def box27928_9_gram16_run0 : Option (Grid 12) := box27928_9_gram16_run0Rows.map Grid.ofRows
private theorem box27928_9_gram16_run0_eq : (box27928_9_gram14_right.bind (run row27928Orientation.signs 32 0x8274847287428732849182914291826194a0219042b7b486b6957364b983b28373828472a06276428691849164914391829142913291a091409192613261734194a021907140a296a196b986b386b6958193b983a062869163914391a2916091409195619261903194a02190)) = box27928_9_gram16_run0 := by decide +kernel

private def box27928_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram16_run0.bind (run row27928Orientation.signs 22 0x8274847287428732849182914291826194a0219042b7b486b6957364b983b28373828472a062764286918491))).map Grid.toRows)
private def box27928_9_gram16_run32 : Option (Grid 12) := box27928_9_gram16_run32Rows.map Grid.ofRows
private theorem box27928_9_gram16_run32_eq : (box27928_9_gram16_run0.bind (run row27928Orientation.signs 22 0x8274847287428732849182914291826194a0219042b7b486b6957364b983b28373828472a062764286918491)) = box27928_9_gram16_run32 := by decide +kernel

private theorem box27928_9_gram16_run : box27928_9_gram14_right.bind (run row27928Orientation.signs 54 0x8274847287428732849182914291826194a0219042b7b486b6957364b983b28373828472a06276428691849164914391829142913291a091409192613261734194a021907140a296a196b986b386b6958193b983a062869163914391a2916091409195619261903194a02190) = box27928_9_gram16_run32 :=
  run_from_eq row27928Orientation.signs 32 22 0x8274847287428732849182914291826194a0219042b7b486b6957364b983b28373828472a06276428691849164914391829142913291a091409192613261734194a021907140a296a196b986b386b6958193b983a062869163914391a2916091409195619261903194a02190 box27928_9_gram16_run0_eq (box27928_9_gram16_run32_eq)

def box27928_9_gram16 : Tree 12 := .close 54 0x8274847287428732849182914291826194a0219042b7b486b6957364b983b28373828472a06276428691849164914391829142913291a091409192613261734194a021907140a296a196b986b386b6958193b983a062869163914391a2916091409195619261903194a02190
private theorem box27928_9_gram16_checked : box27928_9_gram16.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box27928_9_gram16_run (by decide +kernel)

def box27928_9_gram14 : Tree 12 := .split 60 0xb398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b983409194a0b398b986b695b9834091b398b986b695b983b398b98384a9b398b986b685b983a06294a18561b398a296a196b9868691609195619261603195212190 1 9 (60564029881295) box27928_9_gram15 box27928_9_gram16
private theorem box27928_9_gram14_checked : box27928_9_gram14.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box27928_9_gram14_run box27928_9_gram14_left_eq box27928_9_gram14_right_eq box27928_9_gram15_checked box27928_9_gram16_checked

private def box27928_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram13_right.bind (run row27928Orientation.signs 29 0x409194a0409194a0409194a0a2968463a062649143914091926194a02190a296a09185615361a162a06286916391a29160919261603121908410))).map Grid.toRows)
private def box27928_9_gram17_run0 : Option (Grid 12) := box27928_9_gram17_run0Rows.map Grid.ofRows
private theorem box27928_9_gram17_run0_eq : (box27928_9_gram13_right.bind (run row27928Orientation.signs 29 0x409194a0409194a0409194a0a2968463a062649143914091926194a02190a296a09185615361a162a06286916391a29160919261603121908410)) = box27928_9_gram17_run0 := by decide +kernel

private theorem box27928_9_gram17_run : box27928_9_gram13_right.bind (run row27928Orientation.signs 29 0x409194a0409194a0409194a0a2968463a062649143914091926194a02190a296a09185615361a162a06286916391a29160919261603121908410) = box27928_9_gram17_run0 :=
  box27928_9_gram17_run0_eq

private def box27928_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram17_run0 0 0 1 9 (60564029881295) false).map Grid.toRows)
private def box27928_9_gram17_left : Option (Grid 12) := box27928_9_gram17_leftRows.map Grid.ofRows
private theorem box27928_9_gram17_left_eq : splitChild? row27928Orientation.signs box27928_9_gram17_run0 0 0 1 9 (60564029881295) false = box27928_9_gram17_left := by decide +kernel

private def box27928_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_9_gram17_run0 0 0 1 9 (60564029881295) true).map Grid.toRows)
private def box27928_9_gram17_right : Option (Grid 12) := box27928_9_gram17_rightRows.map Grid.ofRows
private theorem box27928_9_gram17_right_eq : splitChild? row27928Orientation.signs box27928_9_gram17_run0 0 0 1 9 (60564029881295) true = box27928_9_gram17_right := by decide +kernel

private def box27928_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram17_left.bind (run row27928Orientation.signs 32 0x90424291409194a021909240942042b7b486b685b28390838472869184916491829142913291a09180914091856192613261852194a02190a196b386b685819385635263a0628691639182913291609140919261903194a02190))).map Grid.toRows)
private def box27928_9_gram18_run0 : Option (Grid 12) := box27928_9_gram18_run0Rows.map Grid.ofRows
private theorem box27928_9_gram18_run0_eq : (box27928_9_gram17_left.bind (run row27928Orientation.signs 32 0x90424291409194a021909240942042b7b486b685b28390838472869184916491829142913291a09180914091856192613261852194a02190a196b386b685819385635263a0628691639182913291609140919261903194a02190)) = box27928_9_gram18_run0 := by decide +kernel

private def box27928_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram18_run0.bind (run row27928Orientation.signs 13 0x90424291409194a021909240942042b7b486b685b28390838472))).map Grid.toRows)
private def box27928_9_gram18_run32 : Option (Grid 12) := box27928_9_gram18_run32Rows.map Grid.ofRows
private theorem box27928_9_gram18_run32_eq : (box27928_9_gram18_run0.bind (run row27928Orientation.signs 13 0x90424291409194a021909240942042b7b486b685b28390838472)) = box27928_9_gram18_run32 := by decide +kernel

private theorem box27928_9_gram18_run : box27928_9_gram17_left.bind (run row27928Orientation.signs 45 0x90424291409194a021909240942042b7b486b685b28390838472869184916491829142913291a09180914091856192613261852194a02190a196b386b685819385635263a0628691639182913291609140919261903194a02190) = box27928_9_gram18_run32 :=
  run_from_eq row27928Orientation.signs 32 13 0x90424291409194a021909240942042b7b486b685b28390838472869184916491829142913291a09180914091856192613261852194a02190a196b386b685819385635263a0628691639182913291609140919261903194a02190 box27928_9_gram18_run0_eq (box27928_9_gram18_run32_eq)

def box27928_9_gram18 : Tree 12 := .close 45 0x90424291409194a021909240942042b7b486b685b28390838472869184916491829142913291a09180914091856192613261852194a02190a196b386b685819385635263a0628691639182913291609140919261903194a02190
private theorem box27928_9_gram18_checked : box27928_9_gram18.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box27928_9_gram18_run (by decide +kernel)

private def box27928_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_9_gram17_right.bind (run row27928Orientation.signs 26 0x82748472874287328491829142919261326194a021907364819373827362a0627642649163914391829142913291609140919031))).map Grid.toRows)
private def box27928_9_gram19_run0 : Option (Grid 12) := box27928_9_gram19_run0Rows.map Grid.ofRows
private theorem box27928_9_gram19_run0_eq : (box27928_9_gram17_right.bind (run row27928Orientation.signs 26 0x82748472874287328491829142919261326194a021907364819373827362a0627642649163914391829142913291609140919031)) = box27928_9_gram19_run0 := by decide +kernel

private theorem box27928_9_gram19_run : box27928_9_gram17_right.bind (run row27928Orientation.signs 26 0x82748472874287328491829142919261326194a021907364819373827362a0627642649163914391829142913291609140919031) = box27928_9_gram19_run0 :=
  box27928_9_gram19_run0_eq

def box27928_9_gram19 : Tree 12 := .close 26 0x82748472874287328491829142919261326194a021907364819373827362a0627642649163914391829142913291609140919031
private theorem box27928_9_gram19_checked : box27928_9_gram19.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box27928_9_gram19_run (by decide +kernel)

def box27928_9_gram17 : Tree 12 := .split 29 0x409194a0409194a0409194a0a2968463a062649143914091926194a02190a296a09185615361a162a06286916391a29160919261603121908410 1 9 (60564029881295) box27928_9_gram18 box27928_9_gram19
private theorem box27928_9_gram17_checked : box27928_9_gram17.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box27928_9_gram17_run box27928_9_gram17_left_eq box27928_9_gram17_right_eq box27928_9_gram18_checked box27928_9_gram19_checked

def box27928_9_gram13 : Tree 12 := .split 8 0x9083a291809152612190a19681939031 1 6 (75621359461139) box27928_9_gram14 box27928_9_gram17
private theorem box27928_9_gram13_checked : box27928_9_gram13.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box27928_9_gram13_run box27928_9_gram13_left_eq box27928_9_gram13_right_eq box27928_9_gram14_checked box27928_9_gram17_checked

def box27928_9_gram7 : Tree 12 := .split 0 0x0 1 9 (49567651904895) box27928_9_gram8 box27928_9_gram13
private theorem box27928_9_gram7_checked : box27928_9_gram7.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box27928_9_gram7_run box27928_9_gram7_left_eq box27928_9_gram7_right_eq box27928_9_gram8_checked box27928_9_gram13_checked

def box27928_9_gram3 : Tree 12 := .split 0 0x0 1 6 (58186708594731) box27928_9_gram4 box27928_9_gram7
theorem box27928_9_gram3_checked : box27928_9_gram3.checkToFrom row27928Orientation.signs (fun _ => false) box27928_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27928_9_gram3_run box27928_9_gram3_left_eq box27928_9_gram3_right_eq box27928_9_gram4_checked box27928_9_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
