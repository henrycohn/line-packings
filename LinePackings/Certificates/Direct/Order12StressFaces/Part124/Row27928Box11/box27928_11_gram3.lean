module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box11.Bounds

/-! # Gram checks for row 27928 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_11_gram3_run : box27928_11_gram2_left.bind (run row27928Orientation.signs 0 0x0) = box27928_11_gram2_left :=
  run_from_zero row27928Orientation.signs 0 box27928_11_gram2_left

private def box27928_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram2_left 0 0 1 6 (60236830485911) false).map Grid.toRows)
private def box27928_11_gram3_left : Option (Grid 12) := box27928_11_gram3_leftRows.map Grid.ofRows
private theorem box27928_11_gram3_left_eq : splitChild? row27928Orientation.signs box27928_11_gram2_left 0 0 1 6 (60236830485911) false = box27928_11_gram3_left := by decide +kernel

private def box27928_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram2_left 0 0 1 6 (60236830485911) true).map Grid.toRows)
private def box27928_11_gram3_right : Option (Grid 12) := box27928_11_gram3_rightRows.map Grid.ofRows
private theorem box27928_11_gram3_right_eq : splitChild? row27928Orientation.signs box27928_11_gram2_left 0 0 1 6 (60236830485911) true = box27928_11_gram3_right := by decide +kernel

private theorem box27928_11_gram4_run : box27928_11_gram3_left.bind (run row27928Orientation.signs 0 0x0) = box27928_11_gram3_left :=
  run_from_zero row27928Orientation.signs 0 box27928_11_gram3_left

private def box27928_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram3_left 0 0 1 9 (51140107279920) false).map Grid.toRows)
private def box27928_11_gram4_left : Option (Grid 12) := box27928_11_gram4_leftRows.map Grid.ofRows
private theorem box27928_11_gram4_left_eq : splitChild? row27928Orientation.signs box27928_11_gram3_left 0 0 1 9 (51140107279920) false = box27928_11_gram4_left := by decide +kernel

private def box27928_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram3_left 0 0 1 9 (51140107279920) true).map Grid.toRows)
private def box27928_11_gram4_right : Option (Grid 12) := box27928_11_gram4_rightRows.map Grid.ofRows
private theorem box27928_11_gram4_right_eq : splitChild? row27928Orientation.signs box27928_11_gram3_left 0 0 1 9 (51140107279920) true = box27928_11_gram4_right := by decide +kernel

private def box27928_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram4_left.bind (run row27928Orientation.signs 7 0x619363b8b398b986b65386916391))).map Grid.toRows)
private def box27928_11_gram5_run0 : Option (Grid 12) := box27928_11_gram5_run0Rows.map Grid.ofRows
private theorem box27928_11_gram5_run0_eq : (box27928_11_gram4_left.bind (run row27928Orientation.signs 7 0x619363b8b398b986b65386916391)) = box27928_11_gram5_run0 := by decide +kernel

private theorem box27928_11_gram5_run : box27928_11_gram4_left.bind (run row27928Orientation.signs 7 0x619363b8b398b986b65386916391) = box27928_11_gram5_run0 :=
  box27928_11_gram5_run0_eq

def box27928_11_gram5 : Tree 12 := .close 7 0x619363b8b398b986b65386916391
private theorem box27928_11_gram5_checked : box27928_11_gram5.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27928_11_gram5_run (by decide +kernel)

private def box27928_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram4_right.bind (run row27928Orientation.signs 32 0xb698b398b986b186b9839083a091809140915061b05194a02190b698b398b986b186b98390836083a091809140919261506194a02190b698b398b986b983908380914091926194a02190b698b398b986b983b698b398b986b983b698b398b986b9839083b698b398b986b983a0918091a081b698b398b986a086b9839083608363b8b698b398b986b983b08394a186918091b398a196b986819386919031))).map Grid.toRows)
private def box27928_11_gram6_run0 : Option (Grid 12) := box27928_11_gram6_run0Rows.map Grid.ofRows
private theorem box27928_11_gram6_run0_eq : (box27928_11_gram4_right.bind (run row27928Orientation.signs 32 0xb698b398b986b186b9839083a091809140915061b05194a02190b698b398b986b186b98390836083a091809140919261506194a02190b698b398b986b983908380914091926194a02190b698b398b986b983b698b398b986b983b698b398b986b9839083b698b398b986b983a0918091a081b698b398b986a086b9839083608363b8b698b398b986b983b08394a186918091b398a196b986819386919031)) = box27928_11_gram6_run0 := by decide +kernel

private def box27928_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram6_run0.bind (run row27928Orientation.signs 32 0xb698b398b986b186b9839083a091809140915061b05194a02190b698b398b986b186b98390836083a091809140919261506194a02190b698b398b986b983908380914091926194a02190b698b398b986b983b698b398b986b983b698b398))).map Grid.toRows)
private def box27928_11_gram6_run32 : Option (Grid 12) := box27928_11_gram6_run32Rows.map Grid.ofRows
private theorem box27928_11_gram6_run32_eq : (box27928_11_gram6_run0.bind (run row27928Orientation.signs 32 0xb698b398b986b186b9839083a091809140915061b05194a02190b698b398b986b186b98390836083a091809140919261506194a02190b698b398b986b983908380914091926194a02190b698b398b986b983b698b398b986b983b698b398)) = box27928_11_gram6_run32 := by decide +kernel

private def box27928_11_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram6_run32.bind (run row27928Orientation.signs 15 0xb698b398b986b186b9839083a091809140915061b05194a02190b698b398))).map Grid.toRows)
private def box27928_11_gram6_run64 : Option (Grid 12) := box27928_11_gram6_run64Rows.map Grid.ofRows
private theorem box27928_11_gram6_run64_eq : (box27928_11_gram6_run32.bind (run row27928Orientation.signs 15 0xb698b398b986b186b9839083a091809140915061b05194a02190b698b398)) = box27928_11_gram6_run64 := by decide +kernel

private theorem box27928_11_gram6_run : box27928_11_gram4_right.bind (run row27928Orientation.signs 79 0xb698b398b986b186b9839083a091809140915061b05194a02190b698b398b986b186b98390836083a091809140919261506194a02190b698b398b986b983908380914091926194a02190b698b398b986b983b698b398b986b983b698b398b986b9839083b698b398b986b983a0918091a081b698b398b986a086b9839083608363b8b698b398b986b983b08394a186918091b398a196b986819386919031) = box27928_11_gram6_run64 :=
  run_from_eq row27928Orientation.signs 32 47 0xb698b398b986b186b9839083a091809140915061b05194a02190b698b398b986b186b98390836083a091809140919261506194a02190b698b398b986b983908380914091926194a02190b698b398b986b983b698b398b986b983b698b398b986b9839083b698b398b986b983a0918091a081b698b398b986a086b9839083608363b8b698b398b986b983b08394a186918091b398a196b986819386919031 box27928_11_gram6_run0_eq (run_from_eq row27928Orientation.signs 32 15 0xb698b398b986b186b9839083a091809140915061b05194a02190b698b398b986b186b98390836083a091809140919261506194a02190b698b398b986b983908380914091926194a02190b698b398b986b983b698b398b986b983b698b398 box27928_11_gram6_run32_eq (box27928_11_gram6_run64_eq))

private def box27928_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram6_run64 0 0 1 6 (42866400445504) false).map Grid.toRows)
private def box27928_11_gram6_left : Option (Grid 12) := box27928_11_gram6_leftRows.map Grid.ofRows
private theorem box27928_11_gram6_left_eq : splitChild? row27928Orientation.signs box27928_11_gram6_run64 0 0 1 6 (42866400445504) false = box27928_11_gram6_left := by decide +kernel

private def box27928_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram6_run64 0 0 1 6 (42866400445504) true).map Grid.toRows)
private def box27928_11_gram6_right : Option (Grid 12) := box27928_11_gram6_rightRows.map Grid.ofRows
private theorem box27928_11_gram6_right_eq : splitChild? row27928Orientation.signs box27928_11_gram6_run64 0 0 1 6 (42866400445504) true = box27928_11_gram6_right := by decide +kernel

private def box27928_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram6_left.bind (run row27928Orientation.signs 15 0x6042649140916031942063b842b7b28386918291429192613261b4903210))).map Grid.toRows)
private def box27928_11_gram7_run0 : Option (Grid 12) := box27928_11_gram7_run0Rows.map Grid.ofRows
private theorem box27928_11_gram7_run0_eq : (box27928_11_gram6_left.bind (run row27928Orientation.signs 15 0x6042649140916031942063b842b7b28386918291429192613261b4903210)) = box27928_11_gram7_run0 := by decide +kernel

private theorem box27928_11_gram7_run : box27928_11_gram6_left.bind (run row27928Orientation.signs 15 0x6042649140916031942063b842b7b28386918291429192613261b4903210) = box27928_11_gram7_run0 :=
  box27928_11_gram7_run0_eq

def box27928_11_gram7 : Tree 12 := .close 15 0x6042649140916031942063b842b7b28386918291429192613261b4903210
private theorem box27928_11_gram7_checked : box27928_11_gram7.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box27928_11_gram7_run (by decide +kernel)

private def box27928_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram6_right.bind (run row27928Orientation.signs 32 0xb094b983b092b4729042429140919261b490b2902190b94092409420b39842b7b986b274b983b2834291409192618261b05194a0b49021903210b698b39842b7b986b186b983b283a09140919261826132615061b051603194a0b490219063b8b698b398a196b986b186b9838691409192615061b051603194a03210))).map Grid.toRows)
private def box27928_11_gram8_run0 : Option (Grid 12) := box27928_11_gram8_run0Rows.map Grid.ofRows
private theorem box27928_11_gram8_run0_eq : (box27928_11_gram6_right.bind (run row27928Orientation.signs 32 0xb094b983b092b4729042429140919261b490b2902190b94092409420b39842b7b986b274b983b2834291409192618261b05194a0b49021903210b698b39842b7b986b186b983b283a09140919261826132615061b051603194a0b490219063b8b698b398a196b986b186b9838691409192615061b051603194a03210)) = box27928_11_gram8_run0 := by decide +kernel

private def box27928_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram8_run0.bind (run row27928Orientation.signs 30 0xb094b983b092b4729042429140919261b490b2902190b94092409420b39842b7b986b274b983b2834291409192618261b05194a0b49021903210b698))).map Grid.toRows)
private def box27928_11_gram8_run32 : Option (Grid 12) := box27928_11_gram8_run32Rows.map Grid.ofRows
private theorem box27928_11_gram8_run32_eq : (box27928_11_gram8_run0.bind (run row27928Orientation.signs 30 0xb094b983b092b4729042429140919261b490b2902190b94092409420b39842b7b986b274b983b2834291409192618261b05194a0b49021903210b698)) = box27928_11_gram8_run32 := by decide +kernel

private theorem box27928_11_gram8_run : box27928_11_gram6_right.bind (run row27928Orientation.signs 62 0xb094b983b092b4729042429140919261b490b2902190b94092409420b39842b7b986b274b983b2834291409192618261b05194a0b49021903210b698b39842b7b986b186b983b283a09140919261826132615061b051603194a0b490219063b8b698b398a196b986b186b9838691409192615061b051603194a03210) = box27928_11_gram8_run32 :=
  run_from_eq row27928Orientation.signs 32 30 0xb094b983b092b4729042429140919261b490b2902190b94092409420b39842b7b986b274b983b2834291409192618261b05194a0b49021903210b698b39842b7b986b186b983b283a09140919261826132615061b051603194a0b490219063b8b698b398a196b986b186b9838691409192615061b051603194a03210 box27928_11_gram8_run0_eq (box27928_11_gram8_run32_eq)

def box27928_11_gram8 : Tree 12 := .close 62 0xb094b983b092b4729042429140919261b490b2902190b94092409420b39842b7b986b274b983b2834291409192618261b05194a0b49021903210b698b39842b7b986b186b983b283a09140919261826132615061b051603194a0b490219063b8b698b398a196b986b186b9838691409192615061b051603194a03210
private theorem box27928_11_gram8_checked : box27928_11_gram8.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box27928_11_gram8_run (by decide +kernel)

def box27928_11_gram6 : Tree 12 := .split 79 0xb698b398b986b186b9839083a091809140915061b05194a02190b698b398b986b186b98390836083a091809140919261506194a02190b698b398b986b983908380914091926194a02190b698b398b986b983b698b398b986b983b698b398b986b9839083b698b398b986b983a0918091a081b698b398b986a086b9839083608363b8b698b398b986b983b08394a186918091b398a196b986819386919031 1 6 (42866400445504) box27928_11_gram7 box27928_11_gram8
private theorem box27928_11_gram6_checked : box27928_11_gram6.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27928_11_gram6_run box27928_11_gram6_left_eq box27928_11_gram6_right_eq box27928_11_gram7_checked box27928_11_gram8_checked

def box27928_11_gram4 : Tree 12 := .split 0 0x0 1 9 (51140107279920) box27928_11_gram5 box27928_11_gram6
private theorem box27928_11_gram4_checked : box27928_11_gram4.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box27928_11_gram4_run box27928_11_gram4_left_eq box27928_11_gram4_right_eq box27928_11_gram5_checked box27928_11_gram6_checked

private theorem box27928_11_gram9_run : box27928_11_gram3_right.bind (run row27928Orientation.signs 0 0x0) = box27928_11_gram3_right :=
  run_from_zero row27928Orientation.signs 0 box27928_11_gram3_right

private def box27928_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram3_right 0 0 1 9 (51140107279920) false).map Grid.toRows)
private def box27928_11_gram9_left : Option (Grid 12) := box27928_11_gram9_leftRows.map Grid.ofRows
private theorem box27928_11_gram9_left_eq : splitChild? row27928Orientation.signs box27928_11_gram3_right 0 0 1 9 (51140107279920) false = box27928_11_gram9_left := by decide +kernel

private def box27928_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram3_right 0 0 1 9 (51140107279920) true).map Grid.toRows)
private def box27928_11_gram9_right : Option (Grid 12) := box27928_11_gram9_rightRows.map Grid.ofRows
private theorem box27928_11_gram9_right_eq : splitChild? row27928Orientation.signs box27928_11_gram3_right 0 0 1 9 (51140107279920) true = box27928_11_gram9_right := by decide +kernel

private def box27928_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram9_left.bind (run row27928Orientation.signs 32 0xb398b986b983908380919521b698b398b986b9839083809152612190b698b398b986b983b698b398b986b983b698b398b986b9839083b698b398b986b983b698b398b983b398b986b98386918091b398b98681938691))).map Grid.toRows)
private def box27928_11_gram10_run0 : Option (Grid 12) := box27928_11_gram10_run0Rows.map Grid.ofRows
private theorem box27928_11_gram10_run0_eq : (box27928_11_gram9_left.bind (run row27928Orientation.signs 32 0xb398b986b983908380919521b698b398b986b9839083809152612190b698b398b986b983b698b398b986b983b698b398b986b9839083b698b398b986b983b698b398b983b398b986b98386918091b398b98681938691)) = box27928_11_gram10_run0 := by decide +kernel

private def box27928_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram10_run0.bind (run row27928Orientation.signs 11 0xb398b986b983908380919521b698b398b986b9839083))).map Grid.toRows)
private def box27928_11_gram10_run32 : Option (Grid 12) := box27928_11_gram10_run32Rows.map Grid.ofRows
private theorem box27928_11_gram10_run32_eq : (box27928_11_gram10_run0.bind (run row27928Orientation.signs 11 0xb398b986b983908380919521b698b398b986b9839083)) = box27928_11_gram10_run32 := by decide +kernel

private theorem box27928_11_gram10_run : box27928_11_gram9_left.bind (run row27928Orientation.signs 43 0xb398b986b983908380919521b698b398b986b9839083809152612190b698b398b986b983b698b398b986b983b698b398b986b9839083b698b398b986b983b698b398b983b398b986b98386918091b398b98681938691) = box27928_11_gram10_run32 :=
  run_from_eq row27928Orientation.signs 32 11 0xb398b986b983908380919521b698b398b986b9839083809152612190b698b398b986b983b698b398b986b983b698b398b986b9839083b698b398b986b983b698b398b983b398b986b98386918091b398b98681938691 box27928_11_gram10_run0_eq (box27928_11_gram10_run32_eq)

private def box27928_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram10_run32 0 0 1 6 (77607260526317) false).map Grid.toRows)
private def box27928_11_gram10_left : Option (Grid 12) := box27928_11_gram10_leftRows.map Grid.ofRows
private theorem box27928_11_gram10_left_eq : splitChild? row27928Orientation.signs box27928_11_gram10_run32 0 0 1 6 (77607260526317) false = box27928_11_gram10_left := by decide +kernel

private def box27928_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram10_run32 0 0 1 6 (77607260526317) true).map Grid.toRows)
private def box27928_11_gram10_right : Option (Grid 12) := box27928_11_gram10_rightRows.map Grid.ofRows
private theorem box27928_11_gram10_right_eq : splitChild? row27928Orientation.signs box27928_11_gram10_run32 0 0 1 6 (77607260526317) true = box27928_11_gram10_right := by decide +kernel

private def box27928_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram10_left.bind (run row27928Orientation.signs 32 0x6042649142914091926160312190942063b842b790838691429180919261b490b2902190b98680b3b983b08390838163869180919261b051219063b8b698b398b196b986b9839083816386918091b261926150616031219063b8b698b398b198b986b98390838163b6538691809140919261219063a9b698b398b986b695b983816394a1a3919261219063b8b398a196b986b695b983b953869195619261))).map Grid.toRows)
private def box27928_11_gram11_run0 : Option (Grid 12) := box27928_11_gram11_run0Rows.map Grid.ofRows
private theorem box27928_11_gram11_run0_eq : (box27928_11_gram10_left.bind (run row27928Orientation.signs 32 0x6042649142914091926160312190942063b842b790838691429180919261b490b2902190b98680b3b983b08390838163869180919261b051219063b8b698b398b196b986b9839083816386918091b261926150616031219063b8b698b398b198b986b98390838163b6538691809140919261219063a9b698b398b986b695b983816394a1a3919261219063b8b398a196b986b695b983b953869195619261)) = box27928_11_gram11_run0 := by decide +kernel

private def box27928_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram11_run0.bind (run row27928Orientation.signs 32 0x6042649142914091926160312190942063b842b790838691429180919261b490b2902190b98680b3b983b08390838163869180919261b051219063b8b698b398b196b986b9839083816386918091b261926150616031219063b8b698b398))).map Grid.toRows)
private def box27928_11_gram11_run32 : Option (Grid 12) := box27928_11_gram11_run32Rows.map Grid.ofRows
private theorem box27928_11_gram11_run32_eq : (box27928_11_gram11_run0.bind (run row27928Orientation.signs 32 0x6042649142914091926160312190942063b842b790838691429180919261b490b2902190b98680b3b983b08390838163869180919261b051219063b8b698b398b196b986b9839083816386918091b261926150616031219063b8b698b398)) = box27928_11_gram11_run32 := by decide +kernel

private def box27928_11_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram11_run32.bind (run row27928Orientation.signs 15 0x6042649142914091926160312190942063b842b790838691429180919261))).map Grid.toRows)
private def box27928_11_gram11_run64 : Option (Grid 12) := box27928_11_gram11_run64Rows.map Grid.ofRows
private theorem box27928_11_gram11_run64_eq : (box27928_11_gram11_run32.bind (run row27928Orientation.signs 15 0x6042649142914091926160312190942063b842b790838691429180919261)) = box27928_11_gram11_run64 := by decide +kernel

private theorem box27928_11_gram11_run : box27928_11_gram10_left.bind (run row27928Orientation.signs 79 0x6042649142914091926160312190942063b842b790838691429180919261b490b2902190b98680b3b983b08390838163869180919261b051219063b8b698b398b196b986b9839083816386918091b261926150616031219063b8b698b398b198b986b98390838163b6538691809140919261219063a9b698b398b986b695b983816394a1a3919261219063b8b398a196b986b695b983b953869195619261) = box27928_11_gram11_run64 :=
  run_from_eq row27928Orientation.signs 32 47 0x6042649142914091926160312190942063b842b790838691429180919261b490b2902190b98680b3b983b08390838163869180919261b051219063b8b698b398b196b986b9839083816386918091b261926150616031219063b8b698b398b198b986b98390838163b6538691809140919261219063a9b698b398b986b695b983816394a1a3919261219063b8b398a196b986b695b983b953869195619261 box27928_11_gram11_run0_eq (run_from_eq row27928Orientation.signs 32 15 0x6042649142914091926160312190942063b842b790838691429180919261b490b2902190b98680b3b983b08390838163869180919261b051219063b8b698b398b196b986b9839083816386918091b261926150616031219063b8b698b398 box27928_11_gram11_run32_eq (box27928_11_gram11_run64_eq))

def box27928_11_gram11 : Tree 12 := .close 79 0x6042649142914091926160312190942063b842b790838691429180919261b490b2902190b98680b3b983b08390838163869180919261b051219063b8b698b398b196b986b9839083816386918091b261926150616031219063b8b698b398b198b986b98390838163b6538691809140919261219063a9b698b398b986b695b983816394a1a3919261219063b8b398a196b986b695b983b953869195619261
private theorem box27928_11_gram11_checked : box27928_11_gram11.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box27928_11_gram11_run (by decide +kernel)

private def box27928_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram10_right.bind (run row27928Orientation.signs 11 0xb398b983b398b98394a1a031b398a196b165b9539561))).map Grid.toRows)
private def box27928_11_gram12_run0 : Option (Grid 12) := box27928_11_gram12_run0Rows.map Grid.ofRows
private theorem box27928_11_gram12_run0_eq : (box27928_11_gram10_right.bind (run row27928Orientation.signs 11 0xb398b983b398b98394a1a031b398a196b165b9539561)) = box27928_11_gram12_run0 := by decide +kernel

private theorem box27928_11_gram12_run : box27928_11_gram10_right.bind (run row27928Orientation.signs 11 0xb398b983b398b98394a1a031b398a196b165b9539561) = box27928_11_gram12_run0 :=
  box27928_11_gram12_run0_eq

private def box27928_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram12_run0 0 0 1 9 (40382098101341) false).map Grid.toRows)
private def box27928_11_gram12_left : Option (Grid 12) := box27928_11_gram12_leftRows.map Grid.ofRows
private theorem box27928_11_gram12_left_eq : splitChild? row27928Orientation.signs box27928_11_gram12_run0 0 0 1 9 (40382098101341) false = box27928_11_gram12_left := by decide +kernel

private def box27928_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram12_run0 0 0 1 9 (40382098101341) true).map Grid.toRows)
private def box27928_11_gram12_right : Option (Grid 12) := box27928_11_gram12_rightRows.map Grid.ofRows
private theorem box27928_11_gram12_right_eq : splitChild? row27928Orientation.signs box27928_11_gram12_run0 0 0 1 9 (40382098101341) true = box27928_11_gram12_right := by decide +kernel

private def box27928_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram12_left.bind (run row27928Orientation.signs 25 0x42b7b491b2914291b198b196b986b983b65394a186915361b261219063b8b398b198a196b986b6958193b983b65386916391))).map Grid.toRows)
private def box27928_11_gram13_run0 : Option (Grid 12) := box27928_11_gram13_run0Rows.map Grid.ofRows
private theorem box27928_11_gram13_run0_eq : (box27928_11_gram12_left.bind (run row27928Orientation.signs 25 0x42b7b491b2914291b198b196b986b983b65394a186915361b261219063b8b398b198a196b986b6958193b983b65386916391)) = box27928_11_gram13_run0 := by decide +kernel

private theorem box27928_11_gram13_run : box27928_11_gram12_left.bind (run row27928Orientation.signs 25 0x42b7b491b2914291b198b196b986b983b65394a186915361b261219063b8b398b198a196b986b6958193b983b65386916391) = box27928_11_gram13_run0 :=
  box27928_11_gram13_run0_eq

def box27928_11_gram13 : Tree 12 := .close 25 0x42b7b491b2914291b198b196b986b983b65394a186915361b261219063b8b398b198a196b986b6958193b983b65386916391
private theorem box27928_11_gram13_checked : box27928_11_gram13.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box27928_11_gram13_run (by decide +kernel)

private def box27928_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram12_right.bind (run row27928Orientation.signs 32 0xb32032b8b0a8b398b986b695b094ba74b274b983b472a062a742604242914091b490b29021909420b39842b7a296b986b695b274b983b283b08390836491829142913291809140919261b06194a0b4902190b39842b7b986b186b695b983b283b0839083a06282913291809140919261b061b4902190b398ba96a296b986b186b695b983b0839083608394a1a8918691809140919261b06194a02190b398a196b986b186b69581938093b983b95386916391a291a0916091409195619031))).map Grid.toRows)
private def box27928_11_gram14_run0 : Option (Grid 12) := box27928_11_gram14_run0Rows.map Grid.ofRows
private theorem box27928_11_gram14_run0_eq : (box27928_11_gram12_right.bind (run row27928Orientation.signs 32 0xb32032b8b0a8b398b986b695b094ba74b274b983b472a062a742604242914091b490b29021909420b39842b7a296b986b695b274b983b283b08390836491829142913291809140919261b06194a0b4902190b39842b7b986b186b695b983b283b0839083a06282913291809140919261b061b4902190b398ba96a296b986b186b695b983b0839083608394a1a8918691809140919261b06194a02190b398a196b986b186b69581938093b983b95386916391a291a0916091409195619031)) = box27928_11_gram14_run0 := by decide +kernel

private def box27928_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram14_run0.bind (run row27928Orientation.signs 32 0xb32032b8b0a8b398b986b695b094ba74b274b983b472a062a742604242914091b490b29021909420b39842b7a296b986b695b274b983b283b08390836491829142913291809140919261b06194a0b4902190b39842b7b986b186b695b983b283b0839083a06282913291809140919261b061b4902190b398ba96a296b986))).map Grid.toRows)
private def box27928_11_gram14_run32 : Option (Grid 12) := box27928_11_gram14_run32Rows.map Grid.ofRows
private theorem box27928_11_gram14_run32_eq : (box27928_11_gram14_run0.bind (run row27928Orientation.signs 32 0xb32032b8b0a8b398b986b695b094ba74b274b983b472a062a742604242914091b490b29021909420b39842b7a296b986b695b274b983b283b08390836491829142913291809140919261b06194a0b4902190b39842b7b986b186b695b983b283b0839083a06282913291809140919261b061b4902190b398ba96a296b986)) = box27928_11_gram14_run32 := by decide +kernel

private def box27928_11_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram14_run32.bind (run row27928Orientation.signs 31 0xb32032b8b0a8b398b986b695b094ba74b274b983b472a062a742604242914091b490b29021909420b39842b7a296b986b695b274b983b283b08390836491))).map Grid.toRows)
private def box27928_11_gram14_run64 : Option (Grid 12) := box27928_11_gram14_run64Rows.map Grid.ofRows
private theorem box27928_11_gram14_run64_eq : (box27928_11_gram14_run32.bind (run row27928Orientation.signs 31 0xb32032b8b0a8b398b986b695b094ba74b274b983b472a062a742604242914091b490b29021909420b39842b7a296b986b695b274b983b283b08390836491)) = box27928_11_gram14_run64 := by decide +kernel

private theorem box27928_11_gram14_run : box27928_11_gram12_right.bind (run row27928Orientation.signs 95 0xb32032b8b0a8b398b986b695b094ba74b274b983b472a062a742604242914091b490b29021909420b39842b7a296b986b695b274b983b283b08390836491829142913291809140919261b06194a0b4902190b39842b7b986b186b695b983b283b0839083a06282913291809140919261b061b4902190b398ba96a296b986b186b695b983b0839083608394a1a8918691809140919261b06194a02190b398a196b986b186b69581938093b983b95386916391a291a0916091409195619031) = box27928_11_gram14_run64 :=
  run_from_eq row27928Orientation.signs 32 63 0xb32032b8b0a8b398b986b695b094ba74b274b983b472a062a742604242914091b490b29021909420b39842b7a296b986b695b274b983b283b08390836491829142913291809140919261b06194a0b4902190b39842b7b986b186b695b983b283b0839083a06282913291809140919261b061b4902190b398ba96a296b986b186b695b983b0839083608394a1a8918691809140919261b06194a02190b398a196b986b186b69581938093b983b95386916391a291a0916091409195619031 box27928_11_gram14_run0_eq (run_from_eq row27928Orientation.signs 32 31 0xb32032b8b0a8b398b986b695b094ba74b274b983b472a062a742604242914091b490b29021909420b39842b7a296b986b695b274b983b283b08390836491829142913291809140919261b06194a0b4902190b39842b7b986b186b695b983b283b0839083a06282913291809140919261b061b4902190b398ba96a296b986 box27928_11_gram14_run32_eq (box27928_11_gram14_run64_eq))

def box27928_11_gram14 : Tree 12 := .close 95 0xb32032b8b0a8b398b986b695b094ba74b274b983b472a062a742604242914091b490b29021909420b39842b7a296b986b695b274b983b283b08390836491829142913291809140919261b06194a0b4902190b39842b7b986b186b695b983b283b0839083a06282913291809140919261b061b4902190b398ba96a296b986b186b695b983b0839083608394a1a8918691809140919261b06194a02190b398a196b986b186b69581938093b983b95386916391a291a0916091409195619031
private theorem box27928_11_gram14_checked : box27928_11_gram14.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box27928_11_gram14_run (by decide +kernel)

def box27928_11_gram12 : Tree 12 := .split 11 0xb398b983b398b98394a1a031b398a196b165b9539561 1 9 (40382098101341) box27928_11_gram13 box27928_11_gram14
private theorem box27928_11_gram12_checked : box27928_11_gram12.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box27928_11_gram12_run box27928_11_gram12_left_eq box27928_11_gram12_right_eq box27928_11_gram13_checked box27928_11_gram14_checked

def box27928_11_gram10 : Tree 12 := .split 43 0xb398b986b983908380919521b698b398b986b9839083809152612190b698b398b986b983b698b398b986b983b698b398b986b9839083b698b398b986b983b698b398b983b398b986b98386918091b398b98681938691 1 6 (77607260526317) box27928_11_gram11 box27928_11_gram12
private theorem box27928_11_gram10_checked : box27928_11_gram10.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box27928_11_gram10_run box27928_11_gram10_left_eq box27928_11_gram10_right_eq box27928_11_gram11_checked box27928_11_gram12_checked

private def box27928_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram9_right.bind (run row27928Orientation.signs 9 0xa0915261a062a29160912190a19681939031))).map Grid.toRows)
private def box27928_11_gram15_run0 : Option (Grid 12) := box27928_11_gram15_run0Rows.map Grid.ofRows
private theorem box27928_11_gram15_run0_eq : (box27928_11_gram9_right.bind (run row27928Orientation.signs 9 0xa0915261a062a29160912190a19681939031)) = box27928_11_gram15_run0 := by decide +kernel

private theorem box27928_11_gram15_run : box27928_11_gram9_right.bind (run row27928Orientation.signs 9 0xa0915261a062a29160912190a19681939031) = box27928_11_gram15_run0 :=
  box27928_11_gram15_run0_eq

private def box27928_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram15_run0 0 0 1 6 (77607260526317) false).map Grid.toRows)
private def box27928_11_gram15_left : Option (Grid 12) := box27928_11_gram15_leftRows.map Grid.ofRows
private theorem box27928_11_gram15_left_eq : splitChild? row27928Orientation.signs box27928_11_gram15_run0 0 0 1 6 (77607260526317) false = box27928_11_gram15_left := by decide +kernel

private def box27928_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram15_run0 0 0 1 6 (77607260526317) true).map Grid.toRows)
private def box27928_11_gram15_right : Option (Grid 12) := box27928_11_gram15_rightRows.map Grid.ofRows
private theorem box27928_11_gram15_right_eq : splitChild? row27928Orientation.signs box27928_11_gram15_run0 0 0 1 6 (77607260526317) true = box27928_11_gram15_right := by decide +kernel

private def box27928_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram15_left.bind (run row27928Orientation.signs 12 0xb398b98384a9b398b986b68594a18561a196869160319521))).map Grid.toRows)
private def box27928_11_gram16_run0 : Option (Grid 12) := box27928_11_gram16_run0Rows.map Grid.ofRows
private theorem box27928_11_gram16_run0_eq : (box27928_11_gram15_left.bind (run row27928Orientation.signs 12 0xb398b98384a9b398b986b68594a18561a196869160319521)) = box27928_11_gram16_run0 := by decide +kernel

private theorem box27928_11_gram16_run : box27928_11_gram15_left.bind (run row27928Orientation.signs 12 0xb398b98384a9b398b986b68594a18561a196869160319521) = box27928_11_gram16_run0 :=
  box27928_11_gram16_run0_eq

private def box27928_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram16_run0 0 0 1 9 (61898116458499) false).map Grid.toRows)
private def box27928_11_gram16_left : Option (Grid 12) := box27928_11_gram16_leftRows.map Grid.ofRows
private theorem box27928_11_gram16_left_eq : splitChild? row27928Orientation.signs box27928_11_gram16_run0 0 0 1 9 (61898116458499) false = box27928_11_gram16_left := by decide +kernel

private def box27928_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram16_run0 0 0 1 9 (61898116458499) true).map Grid.toRows)
private def box27928_11_gram16_right : Option (Grid 12) := box27928_11_gram16_rightRows.map Grid.ofRows
private theorem box27928_11_gram16_right_eq : splitChild? row27928Orientation.signs box27928_11_gram16_run0 0 0 1 9 (61898116458499) true = box27928_11_gram16_right := by decide +kernel

private def box27928_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram16_left.bind (run row27928Orientation.signs 32 0xb094b0747092b4729742429140919261b051974194a0b490b2902190b94097b842b7b986b186b695b2748764b983b283b0839083764284916491829142913291a091809140919261b05194a0b49021909510b398b986b186b0a5b695ba65b983b08390838691a09180914091506194a0b398a596a196ba86b986b6858193b9836083856386916391a091809160914091956192619031))).map Grid.toRows)
private def box27928_11_gram17_run0 : Option (Grid 12) := box27928_11_gram17_run0Rows.map Grid.ofRows
private theorem box27928_11_gram17_run0_eq : (box27928_11_gram16_left.bind (run row27928Orientation.signs 32 0xb094b0747092b4729742429140919261b051974194a0b490b2902190b94097b842b7b986b186b695b2748764b983b283b0839083764284916491829142913291a091809140919261b05194a0b49021909510b398b986b186b0a5b695ba65b983b08390838691a09180914091506194a0b398a596a196ba86b986b6858193b9836083856386916391a091809160914091956192619031)) = box27928_11_gram17_run0 := by decide +kernel

private def box27928_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram17_run0.bind (run row27928Orientation.signs 32 0xb094b0747092b4729742429140919261b051974194a0b490b2902190b94097b842b7b986b186b695b2748764b983b283b0839083764284916491829142913291a091809140919261b05194a0b49021909510b398b986))).map Grid.toRows)
private def box27928_11_gram17_run32 : Option (Grid 12) := box27928_11_gram17_run32Rows.map Grid.ofRows
private theorem box27928_11_gram17_run32_eq : (box27928_11_gram17_run0.bind (run row27928Orientation.signs 32 0xb094b0747092b4729742429140919261b051974194a0b490b2902190b94097b842b7b986b186b695b2748764b983b283b0839083764284916491829142913291a091809140919261b05194a0b49021909510b398b986)) = box27928_11_gram17_run32 := by decide +kernel

private def box27928_11_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram17_run32.bind (run row27928Orientation.signs 11 0xb094b0747092b4729742429140919261b051974194a0))).map Grid.toRows)
private def box27928_11_gram17_run64 : Option (Grid 12) := box27928_11_gram17_run64Rows.map Grid.ofRows
private theorem box27928_11_gram17_run64_eq : (box27928_11_gram17_run32.bind (run row27928Orientation.signs 11 0xb094b0747092b4729742429140919261b051974194a0)) = box27928_11_gram17_run64 := by decide +kernel

private theorem box27928_11_gram17_run : box27928_11_gram16_left.bind (run row27928Orientation.signs 75 0xb094b0747092b4729742429140919261b051974194a0b490b2902190b94097b842b7b986b186b695b2748764b983b283b0839083764284916491829142913291a091809140919261b05194a0b49021909510b398b986b186b0a5b695ba65b983b08390838691a09180914091506194a0b398a596a196ba86b986b6858193b9836083856386916391a091809160914091956192619031) = box27928_11_gram17_run64 :=
  run_from_eq row27928Orientation.signs 32 43 0xb094b0747092b4729742429140919261b051974194a0b490b2902190b94097b842b7b986b186b695b2748764b983b283b0839083764284916491829142913291a091809140919261b05194a0b49021909510b398b986b186b0a5b695ba65b983b08390838691a09180914091506194a0b398a596a196ba86b986b6858193b9836083856386916391a091809160914091956192619031 box27928_11_gram17_run0_eq (run_from_eq row27928Orientation.signs 32 11 0xb094b0747092b4729742429140919261b051974194a0b490b2902190b94097b842b7b986b186b695b2748764b983b283b0839083764284916491829142913291a091809140919261b05194a0b49021909510b398b986 box27928_11_gram17_run32_eq (box27928_11_gram17_run64_eq))

def box27928_11_gram17 : Tree 12 := .close 75 0xb094b0747092b4729742429140919261b051974194a0b490b2902190b94097b842b7b986b186b695b2748764b983b283b0839083764284916491829142913291a091809140919261b05194a0b49021909510b398b986b186b0a5b695ba65b983b08390838691a09180914091506194a0b398a596a196ba86b986b6858193b9836083856386916391a091809160914091956192619031
private theorem box27928_11_gram17_checked : box27928_11_gram17.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box27928_11_gram17_run (by decide +kernel)

private def box27928_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram16_right.bind (run row27928Orientation.signs 32 0x42b7b274b283829142913291326194a0b4902190b940b386b685b983409185619261b05194a02190b386b186b685a0628691a09140918561506194a0a296a1968193b08386916391a09180916091409192619031))).map Grid.toRows)
private def box27928_11_gram18_run0 : Option (Grid 12) := box27928_11_gram18_run0Rows.map Grid.ofRows
private theorem box27928_11_gram18_run0_eq : (box27928_11_gram16_right.bind (run row27928Orientation.signs 32 0x42b7b274b283829142913291326194a0b4902190b940b386b685b983409185619261b05194a02190b386b186b685a0628691a09140918561506194a0a296a1968193b08386916391a09180916091409192619031)) = box27928_11_gram18_run0 := by decide +kernel

private def box27928_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram18_run0.bind (run row27928Orientation.signs 10 0x42b7b274b283829142913291326194a0b4902190))).map Grid.toRows)
private def box27928_11_gram18_run32 : Option (Grid 12) := box27928_11_gram18_run32Rows.map Grid.ofRows
private theorem box27928_11_gram18_run32_eq : (box27928_11_gram18_run0.bind (run row27928Orientation.signs 10 0x42b7b274b283829142913291326194a0b4902190)) = box27928_11_gram18_run32 := by decide +kernel

private theorem box27928_11_gram18_run : box27928_11_gram16_right.bind (run row27928Orientation.signs 42 0x42b7b274b283829142913291326194a0b4902190b940b386b685b983409185619261b05194a02190b386b186b685a0628691a09140918561506194a0a296a1968193b08386916391a09180916091409192619031) = box27928_11_gram18_run32 :=
  run_from_eq row27928Orientation.signs 32 10 0x42b7b274b283829142913291326194a0b4902190b940b386b685b983409185619261b05194a02190b386b186b685a0628691a09140918561506194a0a296a1968193b08386916391a09180916091409192619031 box27928_11_gram18_run0_eq (box27928_11_gram18_run32_eq)

def box27928_11_gram18 : Tree 12 := .close 42 0x42b7b274b283829142913291326194a0b4902190b940b386b685b983409185619261b05194a02190b386b186b685a0628691a09140918561506194a0a296a1968193b08386916391a09180916091409192619031
private theorem box27928_11_gram18_checked : box27928_11_gram18.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box27928_11_gram18_run (by decide +kernel)

def box27928_11_gram16 : Tree 12 := .split 12 0xb398b98384a9b398b986b68594a18561a196869160319521 1 9 (61898116458499) box27928_11_gram17 box27928_11_gram18
private theorem box27928_11_gram16_checked : box27928_11_gram16.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box27928_11_gram16_run box27928_11_gram16_left_eq box27928_11_gram16_right_eq box27928_11_gram17_checked box27928_11_gram18_checked

private def box27928_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram15_right.bind (run row27928Orientation.signs 23 0x409194a0409194a08463a0626491439194a0841094a6a296a196b165a0628691a291809160914361926164316031))).map Grid.toRows)
private def box27928_11_gram19_run0 : Option (Grid 12) := box27928_11_gram19_run0Rows.map Grid.ofRows
private theorem box27928_11_gram19_run0_eq : (box27928_11_gram15_right.bind (run row27928Orientation.signs 23 0x409194a0409194a08463a0626491439194a0841094a6a296a196b165a0628691a291809160914361926164316031)) = box27928_11_gram19_run0 := by decide +kernel

private theorem box27928_11_gram19_run : box27928_11_gram15_right.bind (run row27928Orientation.signs 23 0x409194a0409194a08463a0626491439194a0841094a6a296a196b165a0628691a291809160914361926164316031) = box27928_11_gram19_run0 :=
  box27928_11_gram19_run0_eq

private def box27928_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram19_run0 0 0 1 9 (61898116458499) false).map Grid.toRows)
private def box27928_11_gram19_left : Option (Grid 12) := box27928_11_gram19_leftRows.map Grid.ofRows
private theorem box27928_11_gram19_left_eq : splitChild? row27928Orientation.signs box27928_11_gram19_run0 0 0 1 9 (61898116458499) false = box27928_11_gram19_left := by decide +kernel

private def box27928_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_11_gram19_run0 0 0 1 9 (61898116458499) true).map Grid.toRows)
private def box27928_11_gram19_right : Option (Grid 12) := box27928_11_gram19_rightRows.map Grid.ofRows
private theorem box27928_11_gram19_right_eq : splitChild? row27928Orientation.signs box27928_11_gram19_run0 0 0 1 9 (61898116458499) true = box27928_11_gram19_right := by decide +kernel

private def box27928_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram19_left.bind (run row27928Orientation.signs 32 0x90626042429140919240942042b7b486b2839083b6538491649182914291329180914091326194a02190b386b6859083a0628691a09180914091856153619261852194a02190a296a19681935263a0628691639182913291609140919261903194a02190))).map Grid.toRows)
private def box27928_11_gram20_run0 : Option (Grid 12) := box27928_11_gram20_run0Rows.map Grid.ofRows
private theorem box27928_11_gram20_run0_eq : (box27928_11_gram19_left.bind (run row27928Orientation.signs 32 0x90626042429140919240942042b7b486b2839083b6538491649182914291329180914091326194a02190b386b6859083a0628691a09180914091856153619261852194a02190a296a19681935263a0628691639182913291609140919261903194a02190)) = box27928_11_gram20_run0 := by decide +kernel

private def box27928_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram20_run0.bind (run row27928Orientation.signs 18 0x90626042429140919240942042b7b486b2839083b6538491649182914291329180914091))).map Grid.toRows)
private def box27928_11_gram20_run32 : Option (Grid 12) := box27928_11_gram20_run32Rows.map Grid.ofRows
private theorem box27928_11_gram20_run32_eq : (box27928_11_gram20_run0.bind (run row27928Orientation.signs 18 0x90626042429140919240942042b7b486b2839083b6538491649182914291329180914091)) = box27928_11_gram20_run32 := by decide +kernel

private theorem box27928_11_gram20_run : box27928_11_gram19_left.bind (run row27928Orientation.signs 50 0x90626042429140919240942042b7b486b2839083b6538491649182914291329180914091326194a02190b386b6859083a0628691a09180914091856153619261852194a02190a296a19681935263a0628691639182913291609140919261903194a02190) = box27928_11_gram20_run32 :=
  run_from_eq row27928Orientation.signs 32 18 0x90626042429140919240942042b7b486b2839083b6538491649182914291329180914091326194a02190b386b6859083a0628691a09180914091856153619261852194a02190a296a19681935263a0628691639182913291609140919261903194a02190 box27928_11_gram20_run0_eq (box27928_11_gram20_run32_eq)

def box27928_11_gram20 : Tree 12 := .close 50 0x90626042429140919240942042b7b486b2839083b6538491649182914291329180914091326194a02190b386b6859083a0628691a09180914091856153619261852194a02190a296a19681935263a0628691639182913291609140919261903194a02190
private theorem box27928_11_gram20_checked : box27928_11_gram20.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box27928_11_gram20_run (by decide +kernel)

private def box27928_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram19_right.bind (run row27928Orientation.signs 32 0x942042b7b486b685b283b3828472874287328691849164918291429132914091856192613261b251852194a0219052967364819373827362a06276428691649163914391829142913291a0916091409195619261903194a02190))).map Grid.toRows)
private def box27928_11_gram21_run0 : Option (Grid 12) := box27928_11_gram21_run0Rows.map Grid.ofRows
private theorem box27928_11_gram21_run0_eq : (box27928_11_gram19_right.bind (run row27928Orientation.signs 32 0x942042b7b486b685b283b3828472874287328691849164918291429132914091856192613261b251852194a0219052967364819373827362a06276428691649163914391829142913291a0916091409195619261903194a02190)) = box27928_11_gram21_run0 := by decide +kernel

private def box27928_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_11_gram21_run0.bind (run row27928Orientation.signs 13 0x942042b7b486b685b283b3828472874287328691849164918291))).map Grid.toRows)
private def box27928_11_gram21_run32 : Option (Grid 12) := box27928_11_gram21_run32Rows.map Grid.ofRows
private theorem box27928_11_gram21_run32_eq : (box27928_11_gram21_run0.bind (run row27928Orientation.signs 13 0x942042b7b486b685b283b3828472874287328691849164918291)) = box27928_11_gram21_run32 := by decide +kernel

private theorem box27928_11_gram21_run : box27928_11_gram19_right.bind (run row27928Orientation.signs 45 0x942042b7b486b685b283b3828472874287328691849164918291429132914091856192613261b251852194a0219052967364819373827362a06276428691649163914391829142913291a0916091409195619261903194a02190) = box27928_11_gram21_run32 :=
  run_from_eq row27928Orientation.signs 32 13 0x942042b7b486b685b283b3828472874287328691849164918291429132914091856192613261b251852194a0219052967364819373827362a06276428691649163914391829142913291a0916091409195619261903194a02190 box27928_11_gram21_run0_eq (box27928_11_gram21_run32_eq)

def box27928_11_gram21 : Tree 12 := .close 45 0x942042b7b486b685b283b3828472874287328691849164918291429132914091856192613261b251852194a0219052967364819373827362a06276428691649163914391829142913291a0916091409195619261903194a02190
private theorem box27928_11_gram21_checked : box27928_11_gram21.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box27928_11_gram21_run (by decide +kernel)

def box27928_11_gram19 : Tree 12 := .split 23 0x409194a0409194a08463a0626491439194a0841094a6a296a196b165a0628691a291809160914361926164316031 1 9 (61898116458499) box27928_11_gram20 box27928_11_gram21
private theorem box27928_11_gram19_checked : box27928_11_gram19.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box27928_11_gram19_run box27928_11_gram19_left_eq box27928_11_gram19_right_eq box27928_11_gram20_checked box27928_11_gram21_checked

def box27928_11_gram15 : Tree 12 := .split 9 0xa0915261a062a29160912190a19681939031 1 6 (77607260526317) box27928_11_gram16 box27928_11_gram19
private theorem box27928_11_gram15_checked : box27928_11_gram15.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box27928_11_gram15_run box27928_11_gram15_left_eq box27928_11_gram15_right_eq box27928_11_gram16_checked box27928_11_gram19_checked

def box27928_11_gram9 : Tree 12 := .split 0 0x0 1 9 (51140107279920) box27928_11_gram10 box27928_11_gram15
private theorem box27928_11_gram9_checked : box27928_11_gram9.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box27928_11_gram9_run box27928_11_gram9_left_eq box27928_11_gram9_right_eq box27928_11_gram10_checked box27928_11_gram15_checked

def box27928_11_gram3 : Tree 12 := .split 0 0x0 1 6 (60236830485911) box27928_11_gram4 box27928_11_gram9
theorem box27928_11_gram3_checked : box27928_11_gram3.checkToFrom row27928Orientation.signs (fun _ => false) box27928_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box27928_11_gram3_run box27928_11_gram3_left_eq box27928_11_gram3_right_eq box27928_11_gram4_checked box27928_11_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
