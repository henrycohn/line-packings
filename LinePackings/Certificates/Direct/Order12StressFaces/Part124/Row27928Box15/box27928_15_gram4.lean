module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box15.Bounds

/-! # Gram checks for row 27928 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_15_gram4_run : box27928_15_gram3_left.bind (run row27928Orientation.signs 0 0x0) = box27928_15_gram3_left :=
  run_from_zero row27928Orientation.signs 0 box27928_15_gram3_left

private def box27928_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram3_left 0 0 1 9 (54291973311744) false).map Grid.toRows)
private def box27928_15_gram4_left : Option (Grid 12) := box27928_15_gram4_leftRows.map Grid.ofRows
private theorem box27928_15_gram4_left_eq : splitChild? row27928Orientation.signs box27928_15_gram3_left 0 0 1 9 (54291973311744) false = box27928_15_gram4_left := by decide +kernel

private def box27928_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram3_left 0 0 1 9 (54291973311744) true).map Grid.toRows)
private def box27928_15_gram4_right : Option (Grid 12) := box27928_15_gram4_rightRows.map Grid.ofRows
private theorem box27928_15_gram4_right_eq : splitChild? row27928Orientation.signs box27928_15_gram3_left 0 0 1 9 (54291973311744) true = box27928_15_gram4_right := by decide +kernel

private def box27928_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram4_left.bind (run row27928Orientation.signs 23 0x63b8b398b983b953b653869163919561536163a9b39881936193b983a39163b8b398a196b9869586b65386916391))).map Grid.toRows)
private def box27928_15_gram5_run0 : Option (Grid 12) := box27928_15_gram5_run0Rows.map Grid.ofRows
private theorem box27928_15_gram5_run0_eq : (box27928_15_gram4_left.bind (run row27928Orientation.signs 23 0x63b8b398b983b953b653869163919561536163a9b39881936193b983a39163b8b398a196b9869586b65386916391)) = box27928_15_gram5_run0 := by decide +kernel

private theorem box27928_15_gram5_run : box27928_15_gram4_left.bind (run row27928Orientation.signs 23 0x63b8b398b983b953b653869163919561536163a9b39881936193b983a39163b8b398a196b9869586b65386916391) = box27928_15_gram5_run0 :=
  box27928_15_gram5_run0_eq

def box27928_15_gram5 : Tree 12 := .close 23 0x63b8b398b983b953b653869163919561536163a9b39881936193b983a39163b8b398a196b9869586b65386916391
private theorem box27928_15_gram5_checked : box27928_15_gram5.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box27928_15_gram5_run (by decide +kernel)

private def box27928_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram4_right.bind (run row27928Orientation.signs 8 0xb398b98363b8b398b986819386919031))).map Grid.toRows)
private def box27928_15_gram6_run0 : Option (Grid 12) := box27928_15_gram6_run0Rows.map Grid.ofRows
private theorem box27928_15_gram6_run0_eq : (box27928_15_gram4_right.bind (run row27928Orientation.signs 8 0xb398b98363b8b398b986819386919031)) = box27928_15_gram6_run0 := by decide +kernel

private theorem box27928_15_gram6_run : box27928_15_gram4_right.bind (run row27928Orientation.signs 8 0xb398b98363b8b398b986819386919031) = box27928_15_gram6_run0 :=
  box27928_15_gram6_run0_eq

private def box27928_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram6_run0 0 0 1 6 (47152183471921) false).map Grid.toRows)
private def box27928_15_gram6_left : Option (Grid 12) := box27928_15_gram6_leftRows.map Grid.ofRows
private theorem box27928_15_gram6_left_eq : splitChild? row27928Orientation.signs box27928_15_gram6_run0 0 0 1 6 (47152183471921) false = box27928_15_gram6_left := by decide +kernel

private def box27928_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram6_run0 0 0 1 6 (47152183471921) true).map Grid.toRows)
private def box27928_15_gram6_right : Option (Grid 12) := box27928_15_gram6_rightRows.map Grid.ofRows
private theorem box27928_15_gram6_right_eq : splitChild? row27928Orientation.signs box27928_15_gram6_run0 0 0 1 6 (47152183471921) true = box27928_15_gram6_right := by decide +kernel

private def box27928_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram6_left.bind (run row27928Orientation.signs 14 0x619363b8b398b986b983b653536163b8b398b986b983b65386915361))).map Grid.toRows)
private def box27928_15_gram7_run0 : Option (Grid 12) := box27928_15_gram7_run0Rows.map Grid.ofRows
private theorem box27928_15_gram7_run0_eq : (box27928_15_gram6_left.bind (run row27928Orientation.signs 14 0x619363b8b398b986b983b653536163b8b398b986b983b65386915361)) = box27928_15_gram7_run0 := by decide +kernel

private theorem box27928_15_gram7_run : box27928_15_gram6_left.bind (run row27928Orientation.signs 14 0x619363b8b398b986b983b653536163b8b398b986b983b65386915361) = box27928_15_gram7_run0 :=
  box27928_15_gram7_run0_eq

def box27928_15_gram7 : Tree 12 := .close 14 0x619363b8b398b986b983b653536163b8b398b986b983b65386915361
private theorem box27928_15_gram7_checked : box27928_15_gram7.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box27928_15_gram7_run (by decide +kernel)

private def box27928_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram6_right.bind (run row27928Orientation.signs 32 0xb698b398b165b983409194a0b698b398b986b983409194a0b698b398b986b983409194a0b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983a0915061a031603163b8b698b398a196b986b9838691))).map Grid.toRows)
private def box27928_15_gram8_run0 : Option (Grid 12) := box27928_15_gram8_run0Rows.map Grid.ofRows
private theorem box27928_15_gram8_run0_eq : (box27928_15_gram6_right.bind (run row27928Orientation.signs 32 0xb698b398b165b983409194a0b698b398b986b983409194a0b698b398b986b983409194a0b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983a0915061a031603163b8b698b398a196b986b9838691)) = box27928_15_gram8_run0 := by decide +kernel

private def box27928_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram8_run0.bind (run row27928Orientation.signs 13 0xb698b398b165b983409194a0b698b398b986b983409194a0b698))).map Grid.toRows)
private def box27928_15_gram8_run32 : Option (Grid 12) := box27928_15_gram8_run32Rows.map Grid.ofRows
private theorem box27928_15_gram8_run32_eq : (box27928_15_gram8_run0.bind (run row27928Orientation.signs 13 0xb698b398b165b983409194a0b698b398b986b983409194a0b698)) = box27928_15_gram8_run32 := by decide +kernel

private theorem box27928_15_gram8_run : box27928_15_gram6_right.bind (run row27928Orientation.signs 45 0xb698b398b165b983409194a0b698b398b986b983409194a0b698b398b986b983409194a0b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983a0915061a031603163b8b698b398a196b986b9838691) = box27928_15_gram8_run32 :=
  run_from_eq row27928Orientation.signs 32 13 0xb698b398b165b983409194a0b698b398b986b983409194a0b698b398b986b983409194a0b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983a0915061a031603163b8b698b398a196b986b9838691 box27928_15_gram8_run0_eq (box27928_15_gram8_run32_eq)

private def box27928_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram8_run32 0 0 1 9 (64561018179170) false).map Grid.toRows)
private def box27928_15_gram8_left : Option (Grid 12) := box27928_15_gram8_leftRows.map Grid.ofRows
private theorem box27928_15_gram8_left_eq : splitChild? row27928Orientation.signs box27928_15_gram8_run32 0 0 1 9 (64561018179170) false = box27928_15_gram8_left := by decide +kernel

private def box27928_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram8_run32 0 0 1 9 (64561018179170) true).map Grid.toRows)
private def box27928_15_gram8_right : Option (Grid 12) := box27928_15_gram8_rightRows.map Grid.ofRows
private theorem box27928_15_gram8_right_eq : splitChild? row27928Orientation.signs box27928_15_gram8_run32 0 0 1 9 (64561018179170) true = box27928_15_gram8_right := by decide +kernel

private def box27928_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram8_left.bind (run row27928Orientation.signs 32 0xb4724291b490b2902190942042b7b986b274b983b08390834291809140919261b05194a0b490b2902190b698b398b198b986b6958193b983b08390838691a0918091409195619261b051903194a021909510))).map Grid.toRows)
private def box27928_15_gram9_run0 : Option (Grid 12) := box27928_15_gram9_run0Rows.map Grid.ofRows
private theorem box27928_15_gram9_run0_eq : (box27928_15_gram8_left.bind (run row27928Orientation.signs 32 0xb4724291b490b2902190942042b7b986b274b983b08390834291809140919261b05194a0b490b2902190b698b398b198b986b6958193b983b08390838691a0918091409195619261b051903194a021909510)) = box27928_15_gram9_run0 := by decide +kernel

private def box27928_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram9_run0.bind (run row27928Orientation.signs 9 0xb4724291b490b2902190942042b7b986b274))).map Grid.toRows)
private def box27928_15_gram9_run32 : Option (Grid 12) := box27928_15_gram9_run32Rows.map Grid.ofRows
private theorem box27928_15_gram9_run32_eq : (box27928_15_gram9_run0.bind (run row27928Orientation.signs 9 0xb4724291b490b2902190942042b7b986b274)) = box27928_15_gram9_run32 := by decide +kernel

private theorem box27928_15_gram9_run : box27928_15_gram8_left.bind (run row27928Orientation.signs 41 0xb4724291b490b2902190942042b7b986b274b983b08390834291809140919261b05194a0b490b2902190b698b398b198b986b6958193b983b08390838691a0918091409195619261b051903194a021909510) = box27928_15_gram9_run32 :=
  run_from_eq row27928Orientation.signs 32 9 0xb4724291b490b2902190942042b7b986b274b983b08390834291809140919261b05194a0b490b2902190b698b398b198b986b6958193b983b08390838691a0918091409195619261b051903194a021909510 box27928_15_gram9_run0_eq (box27928_15_gram9_run32_eq)

def box27928_15_gram9 : Tree 12 := .close 41 0xb4724291b490b2902190942042b7b986b274b983b08390834291809140919261b05194a0b490b2902190b698b398b198b986b6958193b983b08390838691a0918091409195619261b051903194a021909510
private theorem box27928_15_gram9_checked : box27928_15_gram9.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box27928_15_gram9_run (by decide +kernel)

private def box27928_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram8_right.bind (run row27928Orientation.signs 32 0x942042b7b27442914091926194a0b490b2902190b940b983a09140919261b05194a02190b398a196b986b1868193b983b0838691a091809140919261903194a02190))).map Grid.toRows)
private def box27928_15_gram10_run0 : Option (Grid 12) := box27928_15_gram10_run0Rows.map Grid.ofRows
private theorem box27928_15_gram10_run0_eq : (box27928_15_gram8_right.bind (run row27928Orientation.signs 32 0x942042b7b27442914091926194a0b490b2902190b940b983a09140919261b05194a02190b398a196b986b1868193b983b0838691a091809140919261903194a02190)) = box27928_15_gram10_run0 := by decide +kernel

private def box27928_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram10_run0.bind (run row27928Orientation.signs 1 0x9420))).map Grid.toRows)
private def box27928_15_gram10_run32 : Option (Grid 12) := box27928_15_gram10_run32Rows.map Grid.ofRows
private theorem box27928_15_gram10_run32_eq : (box27928_15_gram10_run0.bind (run row27928Orientation.signs 1 0x9420)) = box27928_15_gram10_run32 := by decide +kernel

private theorem box27928_15_gram10_run : box27928_15_gram8_right.bind (run row27928Orientation.signs 33 0x942042b7b27442914091926194a0b490b2902190b940b983a09140919261b05194a02190b398a196b986b1868193b983b0838691a091809140919261903194a02190) = box27928_15_gram10_run32 :=
  run_from_eq row27928Orientation.signs 32 1 0x942042b7b27442914091926194a0b490b2902190b940b983a09140919261b05194a02190b398a196b986b1868193b983b0838691a091809140919261903194a02190 box27928_15_gram10_run0_eq (box27928_15_gram10_run32_eq)

def box27928_15_gram10 : Tree 12 := .close 33 0x942042b7b27442914091926194a0b490b2902190b940b983a09140919261b05194a02190b398a196b986b1868193b983b0838691a091809140919261903194a02190
private theorem box27928_15_gram10_checked : box27928_15_gram10.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box27928_15_gram10_run (by decide +kernel)

def box27928_15_gram8 : Tree 12 := .split 45 0xb698b398b165b983409194a0b698b398b986b983409194a0b698b398b986b983409194a0b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983a0915061a031603163b8b698b398a196b986b9838691 1 9 (64561018179170) box27928_15_gram9 box27928_15_gram10
private theorem box27928_15_gram8_checked : box27928_15_gram8.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box27928_15_gram8_run box27928_15_gram8_left_eq box27928_15_gram8_right_eq box27928_15_gram9_checked box27928_15_gram10_checked

def box27928_15_gram6 : Tree 12 := .split 8 0xb398b98363b8b398b986819386919031 1 6 (47152183471921) box27928_15_gram7 box27928_15_gram8
private theorem box27928_15_gram6_checked : box27928_15_gram6.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box27928_15_gram6_run box27928_15_gram6_left_eq box27928_15_gram6_right_eq box27928_15_gram7_checked box27928_15_gram8_checked

def box27928_15_gram4 : Tree 12 := .split 0 0x0 1 9 (54291973311744) box27928_15_gram5 box27928_15_gram6
theorem box27928_15_gram4_checked : box27928_15_gram4.checkToFrom row27928Orientation.signs (fun _ => false) box27928_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box27928_15_gram4_run box27928_15_gram4_left_eq box27928_15_gram4_right_eq box27928_15_gram5_checked box27928_15_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
