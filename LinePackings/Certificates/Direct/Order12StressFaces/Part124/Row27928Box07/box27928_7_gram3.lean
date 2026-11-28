module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box07.Bounds

/-! # Gram checks for row 27928 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_7_gram3_run : box27928_7_gram2_left.bind (run row27928Orientation.signs 0 0x0) = box27928_7_gram2_left :=
  run_from_zero row27928Orientation.signs 0 box27928_7_gram2_left

private def box27928_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram2_left 0 0 1 6 (56161769051340) false).map Grid.toRows)
private def box27928_7_gram3_left : Option (Grid 12) := box27928_7_gram3_leftRows.map Grid.ofRows
private theorem box27928_7_gram3_left_eq : splitChild? row27928Orientation.signs box27928_7_gram2_left 0 0 1 6 (56161769051340) false = box27928_7_gram3_left := by decide +kernel

private def box27928_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram2_left 0 0 1 6 (56161769051340) true).map Grid.toRows)
private def box27928_7_gram3_right : Option (Grid 12) := box27928_7_gram3_rightRows.map Grid.ofRows
private theorem box27928_7_gram3_right_eq : splitChild? row27928Orientation.signs box27928_7_gram2_left 0 0 1 6 (56161769051340) true = box27928_7_gram3_right := by decide +kernel

private def box27928_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram3_left.bind (run row27928Orientation.signs 18 0xb698b398b986b983b698b398b983b398b986b983b698b398b983b398b983b398b9868691))).map Grid.toRows)
private def box27928_7_gram4_run0 : Option (Grid 12) := box27928_7_gram4_run0Rows.map Grid.ofRows
private theorem box27928_7_gram4_run0_eq : (box27928_7_gram3_left.bind (run row27928Orientation.signs 18 0xb698b398b986b983b698b398b983b398b986b983b698b398b983b398b983b398b9868691)) = box27928_7_gram4_run0 := by decide +kernel

private theorem box27928_7_gram4_run : box27928_7_gram3_left.bind (run row27928Orientation.signs 18 0xb698b398b986b983b698b398b983b398b986b983b698b398b983b398b983b398b9868691) = box27928_7_gram4_run0 :=
  box27928_7_gram4_run0_eq

private def box27928_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram4_run0 0 0 1 9 (47997934405020) false).map Grid.toRows)
private def box27928_7_gram4_left : Option (Grid 12) := box27928_7_gram4_leftRows.map Grid.ofRows
private theorem box27928_7_gram4_left_eq : splitChild? row27928Orientation.signs box27928_7_gram4_run0 0 0 1 9 (47997934405020) false = box27928_7_gram4_left := by decide +kernel

private def box27928_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram4_run0 0 0 1 9 (47997934405020) true).map Grid.toRows)
private def box27928_7_gram4_right : Option (Grid 12) := box27928_7_gram4_rightRows.map Grid.ofRows
private theorem box27928_7_gram4_right_eq : splitChild? row27928Orientation.signs box27928_7_gram4_run0 0 0 1 9 (47997934405020) true = box27928_7_gram4_right := by decide +kernel

private def box27928_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram4_left.bind (run row27928Orientation.signs 3 0x619363b88691))).map Grid.toRows)
private def box27928_7_gram5_run0 : Option (Grid 12) := box27928_7_gram5_run0Rows.map Grid.ofRows
private theorem box27928_7_gram5_run0_eq : (box27928_7_gram4_left.bind (run row27928Orientation.signs 3 0x619363b88691)) = box27928_7_gram5_run0 := by decide +kernel

private theorem box27928_7_gram5_run : box27928_7_gram4_left.bind (run row27928Orientation.signs 3 0x619363b88691) = box27928_7_gram5_run0 :=
  box27928_7_gram5_run0_eq

def box27928_7_gram5 : Tree 12 := .close 3 0x619363b88691
private theorem box27928_7_gram5_checked : box27928_7_gram5.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27928_7_gram5_run (by decide +kernel)

private def box27928_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram4_right.bind (run row27928Orientation.signs 32 0x942042b7b283409192618261326194a0b49021903210b398b986b9839083a09180914091b05194a02190b698b398b986b186a086b98390836083b65394a1a09180919261506160316021219063b8b398b986a1868193b983b08386918091926190312190))).map Grid.toRows)
private def box27928_7_gram6_run0 : Option (Grid 12) := box27928_7_gram6_run0Rows.map Grid.ofRows
private theorem box27928_7_gram6_run0_eq : (box27928_7_gram4_right.bind (run row27928Orientation.signs 32 0x942042b7b283409192618261326194a0b49021903210b398b986b9839083a09180914091b05194a02190b698b398b986b186a086b98390836083b65394a1a09180919261506160316021219063b8b398b986a1868193b983b08386918091926190312190)) = box27928_7_gram6_run0 := by decide +kernel

private def box27928_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram6_run0.bind (run row27928Orientation.signs 18 0x942042b7b283409192618261326194a0b49021903210b398b986b9839083a09180914091))).map Grid.toRows)
private def box27928_7_gram6_run32 : Option (Grid 12) := box27928_7_gram6_run32Rows.map Grid.ofRows
private theorem box27928_7_gram6_run32_eq : (box27928_7_gram6_run0.bind (run row27928Orientation.signs 18 0x942042b7b283409192618261326194a0b49021903210b398b986b9839083a09180914091)) = box27928_7_gram6_run32 := by decide +kernel

private theorem box27928_7_gram6_run : box27928_7_gram4_right.bind (run row27928Orientation.signs 50 0x942042b7b283409192618261326194a0b49021903210b398b986b9839083a09180914091b05194a02190b698b398b986b186a086b98390836083b65394a1a09180919261506160316021219063b8b398b986a1868193b983b08386918091926190312190) = box27928_7_gram6_run32 :=
  run_from_eq row27928Orientation.signs 32 18 0x942042b7b283409192618261326194a0b49021903210b398b986b9839083a09180914091b05194a02190b698b398b986b186a086b98390836083b65394a1a09180919261506160316021219063b8b398b986a1868193b983b08386918091926190312190 box27928_7_gram6_run0_eq (box27928_7_gram6_run32_eq)

def box27928_7_gram6 : Tree 12 := .close 50 0x942042b7b283409192618261326194a0b49021903210b398b986b9839083a09180914091b05194a02190b698b398b986b186a086b98390836083b65394a1a09180919261506160316021219063b8b398b986a1868193b983b08386918091926190312190
private theorem box27928_7_gram6_checked : box27928_7_gram6.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box27928_7_gram6_run (by decide +kernel)

def box27928_7_gram4 : Tree 12 := .split 18 0xb698b398b986b983b698b398b983b398b986b983b698b398b983b398b983b398b9868691 1 9 (47997934405020) box27928_7_gram5 box27928_7_gram6
private theorem box27928_7_gram4_checked : box27928_7_gram4.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box27928_7_gram4_run box27928_7_gram4_left_eq box27928_7_gram4_right_eq box27928_7_gram5_checked box27928_7_gram6_checked

private theorem box27928_7_gram7_run : box27928_7_gram3_right.bind (run row27928Orientation.signs 0 0x0) = box27928_7_gram3_right :=
  run_from_zero row27928Orientation.signs 0 box27928_7_gram3_right

private def box27928_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram3_right 0 0 1 9 (47997934405020) false).map Grid.toRows)
private def box27928_7_gram7_left : Option (Grid 12) := box27928_7_gram7_leftRows.map Grid.ofRows
private theorem box27928_7_gram7_left_eq : splitChild? row27928Orientation.signs box27928_7_gram3_right 0 0 1 9 (47997934405020) false = box27928_7_gram7_left := by decide +kernel

private def box27928_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram3_right 0 0 1 9 (47997934405020) true).map Grid.toRows)
private def box27928_7_gram7_right : Option (Grid 12) := box27928_7_gram7_rightRows.map Grid.ofRows
private theorem box27928_7_gram7_right_eq : splitChild? row27928Orientation.signs box27928_7_gram3_right 0 0 1 9 (47997934405020) true = box27928_7_gram7_right := by decide +kernel

private def box27928_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram7_left.bind (run row27928Orientation.signs 7 0x9521b398b9868193869152612190))).map Grid.toRows)
private def box27928_7_gram8_run0 : Option (Grid 12) := box27928_7_gram8_run0Rows.map Grid.ofRows
private theorem box27928_7_gram8_run0_eq : (box27928_7_gram7_left.bind (run row27928Orientation.signs 7 0x9521b398b9868193869152612190)) = box27928_7_gram8_run0 := by decide +kernel

private theorem box27928_7_gram8_run : box27928_7_gram7_left.bind (run row27928Orientation.signs 7 0x9521b398b9868193869152612190) = box27928_7_gram8_run0 :=
  box27928_7_gram8_run0_eq

private def box27928_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram8_run0 0 0 1 6 (73669352840620) false).map Grid.toRows)
private def box27928_7_gram8_left : Option (Grid 12) := box27928_7_gram8_leftRows.map Grid.ofRows
private theorem box27928_7_gram8_left_eq : splitChild? row27928Orientation.signs box27928_7_gram8_run0 0 0 1 6 (73669352840620) false = box27928_7_gram8_left := by decide +kernel

private def box27928_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram8_run0 0 0 1 6 (73669352840620) true).map Grid.toRows)
private def box27928_7_gram8_right : Option (Grid 12) := box27928_7_gram8_rightRows.map Grid.ofRows
private theorem box27928_7_gram8_right_eq : splitChild? row27928Orientation.signs box27928_7_gram8_run0 0 0 1 6 (73669352840620) true = box27928_7_gram8_right := by decide +kernel

private def box27928_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram8_left.bind (run row27928Orientation.signs 32 0x9421942042b7b28382914091b4903210b398b986b0a5ba93b9838163b65394a1a09132615061a0316031219063b8b398ba96a596a196ba86b986a386b695b983b0838691809195619261))).map Grid.toRows)
private def box27928_7_gram9_run0 : Option (Grid 12) := box27928_7_gram9_run0Rows.map Grid.ofRows
private theorem box27928_7_gram9_run0_eq : (box27928_7_gram8_left.bind (run row27928Orientation.signs 32 0x9421942042b7b28382914091b4903210b398b986b0a5ba93b9838163b65394a1a09132615061a0316031219063b8b398ba96a596a196ba86b986a386b695b983b0838691809195619261)) = box27928_7_gram9_run0 := by decide +kernel

private def box27928_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram9_run0.bind (run row27928Orientation.signs 5 0x9421942042b7b2838291))).map Grid.toRows)
private def box27928_7_gram9_run32 : Option (Grid 12) := box27928_7_gram9_run32Rows.map Grid.ofRows
private theorem box27928_7_gram9_run32_eq : (box27928_7_gram9_run0.bind (run row27928Orientation.signs 5 0x9421942042b7b2838291)) = box27928_7_gram9_run32 := by decide +kernel

private theorem box27928_7_gram9_run : box27928_7_gram8_left.bind (run row27928Orientation.signs 37 0x9421942042b7b28382914091b4903210b398b986b0a5ba93b9838163b65394a1a09132615061a0316031219063b8b398ba96a596a196ba86b986a386b695b983b0838691809195619261) = box27928_7_gram9_run32 :=
  run_from_eq row27928Orientation.signs 32 5 0x9421942042b7b28382914091b4903210b398b986b0a5ba93b9838163b65394a1a09132615061a0316031219063b8b398ba96a596a196ba86b986a386b695b983b0838691809195619261 box27928_7_gram9_run0_eq (box27928_7_gram9_run32_eq)

def box27928_7_gram9 : Tree 12 := .close 37 0x9421942042b7b28382914091b4903210b398b986b0a5ba93b9838163b65394a1a09132615061a0316031219063b8b398ba96a596a196ba86b986a386b695b983b0838691809195619261
private theorem box27928_7_gram9_checked : box27928_7_gram9.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box27928_7_gram9_run (by decide +kernel)

private def box27928_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram8_right.bind (run row27928Orientation.signs 32 0xb398b986b186b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b698b98394a1a031b398a196b986b165b9838691))).map Grid.toRows)
private def box27928_7_gram10_run0 : Option (Grid 12) := box27928_7_gram10_run0Rows.map Grid.ofRows
private theorem box27928_7_gram10_run0_eq : (box27928_7_gram8_right.bind (run row27928Orientation.signs 32 0xb398b986b186b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b698b98394a1a031b398a196b986b165b9838691)) = box27928_7_gram10_run0 := by decide +kernel

private def box27928_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram10_run0.bind (run row27928Orientation.signs 15 0xb398b986b186b983b698b398b986b983b698b398b986b983b698b398b986))).map Grid.toRows)
private def box27928_7_gram10_run32 : Option (Grid 12) := box27928_7_gram10_run32Rows.map Grid.ofRows
private theorem box27928_7_gram10_run32_eq : (box27928_7_gram10_run0.bind (run row27928Orientation.signs 15 0xb398b986b186b983b698b398b986b983b698b398b986b983b698b398b986)) = box27928_7_gram10_run32 := by decide +kernel

private theorem box27928_7_gram10_run : box27928_7_gram8_right.bind (run row27928Orientation.signs 47 0xb398b986b186b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b698b98394a1a031b398a196b986b165b9838691) = box27928_7_gram10_run32 :=
  run_from_eq row27928Orientation.signs 32 15 0xb398b986b186b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b698b98394a1a031b398a196b986b165b9838691 box27928_7_gram10_run0_eq (box27928_7_gram10_run32_eq)

private def box27928_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram10_run32 0 0 1 9 (36767074884516) false).map Grid.toRows)
private def box27928_7_gram10_left : Option (Grid 12) := box27928_7_gram10_leftRows.map Grid.ofRows
private theorem box27928_7_gram10_left_eq : splitChild? row27928Orientation.signs box27928_7_gram10_run32 0 0 1 9 (36767074884516) false = box27928_7_gram10_left := by decide +kernel

private def box27928_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram10_run32 0 0 1 9 (36767074884516) true).map Grid.toRows)
private def box27928_7_gram10_right : Option (Grid 12) := box27928_7_gram10_rightRows.map Grid.ofRows
private theorem box27928_7_gram10_right_eq : splitChild? row27928Orientation.signs box27928_7_gram10_run32 0 0 1 9 (36767074884516) true = box27928_7_gram10_right := by decide +kernel

private def box27928_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram10_left.bind (run row27928Orientation.signs 13 0x42b7b491b2914291b4902190b198b1868193b08394a18691b061))).map Grid.toRows)
private def box27928_7_gram11_run0 : Option (Grid 12) := box27928_7_gram11_run0Rows.map Grid.ofRows
private theorem box27928_7_gram11_run0_eq : (box27928_7_gram10_left.bind (run row27928Orientation.signs 13 0x42b7b491b2914291b4902190b198b1868193b08394a18691b061)) = box27928_7_gram11_run0 := by decide +kernel

private theorem box27928_7_gram11_run : box27928_7_gram10_left.bind (run row27928Orientation.signs 13 0x42b7b491b2914291b4902190b198b1868193b08394a18691b061) = box27928_7_gram11_run0 :=
  box27928_7_gram11_run0_eq

def box27928_7_gram11 : Tree 12 := .close 13 0x42b7b491b2914291b4902190b198b1868193b08394a18691b061
private theorem box27928_7_gram11_checked : box27928_7_gram11.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27928_7_gram11_run (by decide +kernel)

private def box27928_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram10_right.bind (run row27928Orientation.signs 32 0x642042b7b28360838691b491649182914291329180914091926194a0b490219063a9b398b986b186b6958193b983b08394a18691a3916391b091a0916091409195619031))).map Grid.toRows)
private def box27928_7_gram12_run0 : Option (Grid 12) := box27928_7_gram12_run0Rows.map Grid.ofRows
private theorem box27928_7_gram12_run0_eq : (box27928_7_gram10_right.bind (run row27928Orientation.signs 32 0x642042b7b28360838691b491649182914291329180914091926194a0b490219063a9b398b986b186b6958193b983b08394a18691a3916391b091a0916091409195619031)) = box27928_7_gram12_run0 := by decide +kernel

private def box27928_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram12_run0.bind (run row27928Orientation.signs 2 0x642042b7))).map Grid.toRows)
private def box27928_7_gram12_run32 : Option (Grid 12) := box27928_7_gram12_run32Rows.map Grid.ofRows
private theorem box27928_7_gram12_run32_eq : (box27928_7_gram12_run0.bind (run row27928Orientation.signs 2 0x642042b7)) = box27928_7_gram12_run32 := by decide +kernel

private theorem box27928_7_gram12_run : box27928_7_gram10_right.bind (run row27928Orientation.signs 34 0x642042b7b28360838691b491649182914291329180914091926194a0b490219063a9b398b986b186b6958193b983b08394a18691a3916391b091a0916091409195619031) = box27928_7_gram12_run32 :=
  run_from_eq row27928Orientation.signs 32 2 0x642042b7b28360838691b491649182914291329180914091926194a0b490219063a9b398b986b186b6958193b983b08394a18691a3916391b091a0916091409195619031 box27928_7_gram12_run0_eq (box27928_7_gram12_run32_eq)

def box27928_7_gram12 : Tree 12 := .close 34 0x642042b7b28360838691b491649182914291329180914091926194a0b490219063a9b398b986b186b6958193b983b08394a18691a3916391b091a0916091409195619031
private theorem box27928_7_gram12_checked : box27928_7_gram12.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27928_7_gram12_run (by decide +kernel)

def box27928_7_gram10 : Tree 12 := .split 47 0xb398b986b186b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986b698b98394a1a031b398a196b986b165b9838691 1 9 (36767074884516) box27928_7_gram11 box27928_7_gram12
private theorem box27928_7_gram10_checked : box27928_7_gram10.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box27928_7_gram10_run box27928_7_gram10_left_eq box27928_7_gram10_right_eq box27928_7_gram11_checked box27928_7_gram12_checked

def box27928_7_gram8 : Tree 12 := .split 7 0x9521b398b9868193869152612190 1 6 (73669352840620) box27928_7_gram9 box27928_7_gram10
private theorem box27928_7_gram8_checked : box27928_7_gram8.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box27928_7_gram8_run box27928_7_gram8_left_eq box27928_7_gram8_right_eq box27928_7_gram9_checked box27928_7_gram10_checked

private def box27928_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram7_right.bind (run row27928Orientation.signs 25 0x84939083439194a0a062a0918091a296b08390836083a06294a18691a2918091926195212190a19681936091526190312190))).map Grid.toRows)
private def box27928_7_gram13_run0 : Option (Grid 12) := box27928_7_gram13_run0Rows.map Grid.ofRows
private theorem box27928_7_gram13_run0_eq : (box27928_7_gram7_right.bind (run row27928Orientation.signs 25 0x84939083439194a0a062a0918091a296b08390836083a06294a18691a2918091926195212190a19681936091526190312190)) = box27928_7_gram13_run0 := by decide +kernel

private theorem box27928_7_gram13_run : box27928_7_gram7_right.bind (run row27928Orientation.signs 25 0x84939083439194a0a062a0918091a296b08390836083a06294a18691a2918091926195212190a19681936091526190312190) = box27928_7_gram13_run0 :=
  box27928_7_gram13_run0_eq

private def box27928_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram13_run0 0 0 1 6 (73669352840620) false).map Grid.toRows)
private def box27928_7_gram13_left : Option (Grid 12) := box27928_7_gram13_leftRows.map Grid.ofRows
private theorem box27928_7_gram13_left_eq : splitChild? row27928Orientation.signs box27928_7_gram13_run0 0 0 1 6 (73669352840620) false = box27928_7_gram13_left := by decide +kernel

private def box27928_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram13_run0 0 0 1 6 (73669352840620) true).map Grid.toRows)
private def box27928_7_gram13_right : Option (Grid 12) := box27928_7_gram13_rightRows.map Grid.ofRows
private theorem box27928_7_gram13_right_eq : splitChild? row27928Orientation.signs box27928_7_gram13_run0 0 0 1 6 (73669352840620) true = box27928_7_gram13_right := by decide +kernel

private def box27928_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram13_left.bind (run row27928Orientation.signs 32 0xb39842b7b983b05194a0b490b398b986b186b695b9834091b05194a0b398b986b186b695b983409194a0b398b986b695b983409194a0b398b986b695b983b283409194a0b398b986b695b983b398b986b695b983b398b986b695b9833210b398b986b695b983a06282914091506194a02190b398a296a196b986b685a06286916091409195618561926160312190))).map Grid.toRows)
private def box27928_7_gram14_run0 : Option (Grid 12) := box27928_7_gram14_run0Rows.map Grid.ofRows
private theorem box27928_7_gram14_run0_eq : (box27928_7_gram13_left.bind (run row27928Orientation.signs 32 0xb39842b7b983b05194a0b490b398b986b186b695b9834091b05194a0b398b986b186b695b983409194a0b398b986b695b983409194a0b398b986b695b983b283409194a0b398b986b695b983b398b986b695b983b398b986b695b9833210b398b986b695b983a06282914091506194a02190b398a296a196b986b685a06286916091409195618561926160312190)) = box27928_7_gram14_run0 := by decide +kernel

private def box27928_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram14_run0.bind (run row27928Orientation.signs 32 0xb39842b7b983b05194a0b490b398b986b186b695b9834091b05194a0b398b986b186b695b983409194a0b398b986b695b983409194a0b398b986b695b983b283409194a0b398b986b695b983b398))).map Grid.toRows)
private def box27928_7_gram14_run32 : Option (Grid 12) := box27928_7_gram14_run32Rows.map Grid.ofRows
private theorem box27928_7_gram14_run32_eq : (box27928_7_gram14_run0.bind (run row27928Orientation.signs 32 0xb39842b7b983b05194a0b490b398b986b186b695b9834091b05194a0b398b986b186b695b983409194a0b398b986b695b983409194a0b398b986b695b983b283409194a0b398b986b695b983b398)) = box27928_7_gram14_run32 := by decide +kernel

private def box27928_7_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram14_run32.bind (run row27928Orientation.signs 7 0xb39842b7b983b05194a0b490b398))).map Grid.toRows)
private def box27928_7_gram14_run64 : Option (Grid 12) := box27928_7_gram14_run64Rows.map Grid.ofRows
private theorem box27928_7_gram14_run64_eq : (box27928_7_gram14_run32.bind (run row27928Orientation.signs 7 0xb39842b7b983b05194a0b490b398)) = box27928_7_gram14_run64 := by decide +kernel

private theorem box27928_7_gram14_run : box27928_7_gram13_left.bind (run row27928Orientation.signs 71 0xb39842b7b983b05194a0b490b398b986b186b695b9834091b05194a0b398b986b186b695b983409194a0b398b986b695b983409194a0b398b986b695b983b283409194a0b398b986b695b983b398b986b695b983b398b986b695b9833210b398b986b695b983a06282914091506194a02190b398a296a196b986b685a06286916091409195618561926160312190) = box27928_7_gram14_run64 :=
  run_from_eq row27928Orientation.signs 32 39 0xb39842b7b983b05194a0b490b398b986b186b695b9834091b05194a0b398b986b186b695b983409194a0b398b986b695b983409194a0b398b986b695b983b283409194a0b398b986b695b983b398b986b695b983b398b986b695b9833210b398b986b695b983a06282914091506194a02190b398a296a196b986b685a06286916091409195618561926160312190 box27928_7_gram14_run0_eq (run_from_eq row27928Orientation.signs 32 7 0xb39842b7b983b05194a0b490b398b986b186b695b9834091b05194a0b398b986b186b695b983409194a0b398b986b695b983409194a0b398b986b695b983b283409194a0b398b986b695b983b398 box27928_7_gram14_run32_eq (box27928_7_gram14_run64_eq))

private def box27928_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram14_run64 0 0 1 9 (59228793925524) false).map Grid.toRows)
private def box27928_7_gram14_left : Option (Grid 12) := box27928_7_gram14_leftRows.map Grid.ofRows
private theorem box27928_7_gram14_left_eq : splitChild? row27928Orientation.signs box27928_7_gram14_run64 0 0 1 9 (59228793925524) false = box27928_7_gram14_left := by decide +kernel

private def box27928_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram14_run64 0 0 1 9 (59228793925524) true).map Grid.toRows)
private def box27928_7_gram14_right : Option (Grid 12) := box27928_7_gram14_rightRows.map Grid.ofRows
private theorem box27928_7_gram14_right_eq : splitChild? row27928Orientation.signs box27928_7_gram14_run64 0 0 1 9 (59228793925524) true = box27928_7_gram14_right := by decide +kernel

private def box27928_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram14_left.bind (run row27928Orientation.signs 29 0xb094b084b983b472847284918291429180914091b05194a02190b398b19842b7b986b2748193b2838691829142913291a0914091926190312190))).map Grid.toRows)
private def box27928_7_gram15_run0 : Option (Grid 12) := box27928_7_gram15_run0Rows.map Grid.ofRows
private theorem box27928_7_gram15_run0_eq : (box27928_7_gram14_left.bind (run row27928Orientation.signs 29 0xb094b084b983b472847284918291429180914091b05194a02190b398b19842b7b986b2748193b2838691829142913291a0914091926190312190)) = box27928_7_gram15_run0 := by decide +kernel

private theorem box27928_7_gram15_run : box27928_7_gram14_left.bind (run row27928Orientation.signs 29 0xb094b084b983b472847284918291429180914091b05194a02190b398b19842b7b986b2748193b2838691829142913291a0914091926190312190) = box27928_7_gram15_run0 :=
  box27928_7_gram15_run0_eq

def box27928_7_gram15 : Tree 12 := .close 29 0xb094b084b983b472847284918291429180914091b05194a02190b398b19842b7b986b2748193b2838691829142913291a0914091926190312190
private theorem box27928_7_gram15_checked : box27928_7_gram15.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box27928_7_gram15_run (by decide +kernel)

private def box27928_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram14_right.bind (run row27928Orientation.signs 24 0x2186827487648472764286918491649182914291926194a0219042b78193b28382913291a091409192619031b4902190))).map Grid.toRows)
private def box27928_7_gram16_run0 : Option (Grid 12) := box27928_7_gram16_run0Rows.map Grid.ofRows
private theorem box27928_7_gram16_run0_eq : (box27928_7_gram14_right.bind (run row27928Orientation.signs 24 0x2186827487648472764286918491649182914291926194a0219042b78193b28382913291a091409192619031b4902190)) = box27928_7_gram16_run0 := by decide +kernel

private theorem box27928_7_gram16_run : box27928_7_gram14_right.bind (run row27928Orientation.signs 24 0x2186827487648472764286918491649182914291926194a0219042b78193b28382913291a091409192619031b4902190) = box27928_7_gram16_run0 :=
  box27928_7_gram16_run0_eq

def box27928_7_gram16 : Tree 12 := .close 24 0x2186827487648472764286918491649182914291926194a0219042b78193b28382913291a091409192619031b4902190
private theorem box27928_7_gram16_checked : box27928_7_gram16.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box27928_7_gram16_run (by decide +kernel)

def box27928_7_gram14 : Tree 12 := .split 71 0xb39842b7b983b05194a0b490b398b986b186b695b9834091b05194a0b398b986b186b695b983409194a0b398b986b695b983409194a0b398b986b695b983b283409194a0b398b986b695b983b398b986b695b983b398b986b695b9833210b398b986b695b983a06282914091506194a02190b398a296a196b986b685a06286916091409195618561926160312190 1 9 (59228793925524) box27928_7_gram15 box27928_7_gram16
private theorem box27928_7_gram14_checked : box27928_7_gram14.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box27928_7_gram14_run box27928_7_gram14_left_eq box27928_7_gram14_right_eq box27928_7_gram15_checked box27928_7_gram16_checked

private def box27928_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram13_right.bind (run row27928Orientation.signs 10 0xa062409194a0a296a06260914091856192616031))).map Grid.toRows)
private def box27928_7_gram17_run0 : Option (Grid 12) := box27928_7_gram17_run0Rows.map Grid.ofRows
private theorem box27928_7_gram17_run0_eq : (box27928_7_gram13_right.bind (run row27928Orientation.signs 10 0xa062409194a0a296a06260914091856192616031)) = box27928_7_gram17_run0 := by decide +kernel

private theorem box27928_7_gram17_run : box27928_7_gram13_right.bind (run row27928Orientation.signs 10 0xa062409194a0a296a06260914091856192616031) = box27928_7_gram17_run0 :=
  box27928_7_gram17_run0_eq

private def box27928_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram17_run0 0 0 1 9 (59228793925524) false).map Grid.toRows)
private def box27928_7_gram17_left : Option (Grid 12) := box27928_7_gram17_leftRows.map Grid.ofRows
private theorem box27928_7_gram17_left_eq : splitChild? row27928Orientation.signs box27928_7_gram17_run0 0 0 1 9 (59228793925524) false = box27928_7_gram17_left := by decide +kernel

private def box27928_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_7_gram17_run0 0 0 1 9 (59228793925524) true).map Grid.toRows)
private def box27928_7_gram17_right : Option (Grid 12) := box27928_7_gram17_rightRows.map Grid.ofRows
private theorem box27928_7_gram17_right_eq : splitChild? row27928Orientation.signs box27928_7_gram17_run0 0 0 1 9 (59228793925524) true = box27928_7_gram17_right := by decide +kernel

private def box27928_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram17_left.bind (run row27928Orientation.signs 24 0x42b7b486b685b283849164918291429185613261852194a02190b386b6858193526386916391829132914091903194a0))).map Grid.toRows)
private def box27928_7_gram18_run0 : Option (Grid 12) := box27928_7_gram18_run0Rows.map Grid.ofRows
private theorem box27928_7_gram18_run0_eq : (box27928_7_gram17_left.bind (run row27928Orientation.signs 24 0x42b7b486b685b283849164918291429185613261852194a02190b386b6858193526386916391829132914091903194a0)) = box27928_7_gram18_run0 := by decide +kernel

private theorem box27928_7_gram18_run : box27928_7_gram17_left.bind (run row27928Orientation.signs 24 0x42b7b486b685b283849164918291429185613261852194a02190b386b6858193526386916391829132914091903194a0) = box27928_7_gram18_run0 :=
  box27928_7_gram18_run0_eq

def box27928_7_gram18 : Tree 12 := .close 24 0x42b7b486b685b283849164918291429185613261852194a02190b386b6858193526386916391829132914091903194a0
private theorem box27928_7_gram18_checked : box27928_7_gram18.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box27928_7_gram18_run (by decide +kernel)

private def box27928_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_7_gram17_right.bind (run row27928Orientation.signs 26 0x8274847287428732849182914291329194a021907364819373827362764264916391439182914291329140919261903194a02190))).map Grid.toRows)
private def box27928_7_gram19_run0 : Option (Grid 12) := box27928_7_gram19_run0Rows.map Grid.ofRows
private theorem box27928_7_gram19_run0_eq : (box27928_7_gram17_right.bind (run row27928Orientation.signs 26 0x8274847287428732849182914291329194a021907364819373827362764264916391439182914291329140919261903194a02190)) = box27928_7_gram19_run0 := by decide +kernel

private theorem box27928_7_gram19_run : box27928_7_gram17_right.bind (run row27928Orientation.signs 26 0x8274847287428732849182914291329194a021907364819373827362764264916391439182914291329140919261903194a02190) = box27928_7_gram19_run0 :=
  box27928_7_gram19_run0_eq

def box27928_7_gram19 : Tree 12 := .close 26 0x8274847287428732849182914291329194a021907364819373827362764264916391439182914291329140919261903194a02190
private theorem box27928_7_gram19_checked : box27928_7_gram19.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box27928_7_gram19_run (by decide +kernel)

def box27928_7_gram17 : Tree 12 := .split 10 0xa062409194a0a296a06260914091856192616031 1 9 (59228793925524) box27928_7_gram18 box27928_7_gram19
private theorem box27928_7_gram17_checked : box27928_7_gram17.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box27928_7_gram17_run box27928_7_gram17_left_eq box27928_7_gram17_right_eq box27928_7_gram18_checked box27928_7_gram19_checked

def box27928_7_gram13 : Tree 12 := .split 25 0x84939083439194a0a062a0918091a296b08390836083a06294a18691a2918091926195212190a19681936091526190312190 1 6 (73669352840620) box27928_7_gram14 box27928_7_gram17
private theorem box27928_7_gram13_checked : box27928_7_gram13.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box27928_7_gram13_run box27928_7_gram13_left_eq box27928_7_gram13_right_eq box27928_7_gram14_checked box27928_7_gram17_checked

def box27928_7_gram7 : Tree 12 := .split 0 0x0 1 9 (47997934405020) box27928_7_gram8 box27928_7_gram13
private theorem box27928_7_gram7_checked : box27928_7_gram7.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box27928_7_gram7_run box27928_7_gram7_left_eq box27928_7_gram7_right_eq box27928_7_gram8_checked box27928_7_gram13_checked

def box27928_7_gram3 : Tree 12 := .split 0 0x0 1 6 (56161769051340) box27928_7_gram4 box27928_7_gram7
theorem box27928_7_gram3_checked : box27928_7_gram3.checkToFrom row27928Orientation.signs (fun _ => false) box27928_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box27928_7_gram3_run box27928_7_gram3_left_eq box27928_7_gram3_right_eq box27928_7_gram4_checked box27928_7_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
