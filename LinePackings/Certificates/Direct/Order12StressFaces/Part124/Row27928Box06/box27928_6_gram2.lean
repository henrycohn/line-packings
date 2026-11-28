module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box06.Bounds

/-! # Gram checks for row 27928 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_6_gram2_run : box27928_6_gram1_left.bind (run row27928Orientation.signs 0 0x0) = box27928_6_gram1_left :=
  run_from_zero row27928Orientation.signs 0 box27928_6_gram1_left

private def box27928_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram1_left 0 0 1 9 (69907557819072) false).map Grid.toRows)
private def box27928_6_gram2_left : Option (Grid 12) := box27928_6_gram2_leftRows.map Grid.ofRows
private theorem box27928_6_gram2_left_eq : splitChild? row27928Orientation.signs box27928_6_gram1_left 0 0 1 9 (69907557819072) false = box27928_6_gram2_left := by decide +kernel

private def box27928_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram1_left 0 0 1 9 (69907557819072) true).map Grid.toRows)
private def box27928_6_gram2_right : Option (Grid 12) := box27928_6_gram2_rightRows.map Grid.ofRows
private theorem box27928_6_gram2_right_eq : splitChild? row27928Orientation.signs box27928_6_gram1_left 0 0 1 9 (69907557819072) true = box27928_6_gram2_right := by decide +kernel

private theorem box27928_6_gram3_run : box27928_6_gram2_left.bind (run row27928Orientation.signs 0 0x0) = box27928_6_gram2_left :=
  run_from_zero row27928Orientation.signs 0 box27928_6_gram2_left

private def box27928_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram2_left 0 0 1 6 (55157798500284) false).map Grid.toRows)
private def box27928_6_gram3_left : Option (Grid 12) := box27928_6_gram3_leftRows.map Grid.ofRows
private theorem box27928_6_gram3_left_eq : splitChild? row27928Orientation.signs box27928_6_gram2_left 0 0 1 6 (55157798500284) false = box27928_6_gram3_left := by decide +kernel

private def box27928_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram2_left 0 0 1 6 (55157798500284) true).map Grid.toRows)
private def box27928_6_gram3_right : Option (Grid 12) := box27928_6_gram3_rightRows.map Grid.ofRows
private theorem box27928_6_gram3_right_eq : splitChild? row27928Orientation.signs box27928_6_gram2_left 0 0 1 6 (55157798500284) true = box27928_6_gram3_right := by decide +kernel

private def box27928_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram3_left.bind (run row27928Orientation.signs 22 0xb698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986a1868163869150616031))).map Grid.toRows)
private def box27928_6_gram4_run0 : Option (Grid 12) := box27928_6_gram4_run0Rows.map Grid.ofRows
private theorem box27928_6_gram4_run0_eq : (box27928_6_gram3_left.bind (run row27928Orientation.signs 22 0xb698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986a1868163869150616031)) = box27928_6_gram4_run0 := by decide +kernel

private theorem box27928_6_gram4_run : box27928_6_gram3_left.bind (run row27928Orientation.signs 22 0xb698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986a1868163869150616031) = box27928_6_gram4_run0 :=
  box27928_6_gram4_run0_eq

private def box27928_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram4_run0 0 0 1 9 (47214192550972) false).map Grid.toRows)
private def box27928_6_gram4_left : Option (Grid 12) := box27928_6_gram4_leftRows.map Grid.ofRows
private theorem box27928_6_gram4_left_eq : splitChild? row27928Orientation.signs box27928_6_gram4_run0 0 0 1 9 (47214192550972) false = box27928_6_gram4_left := by decide +kernel

private def box27928_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram4_run0 0 0 1 9 (47214192550972) true).map Grid.toRows)
private def box27928_6_gram4_right : Option (Grid 12) := box27928_6_gram4_rightRows.map Grid.ofRows
private theorem box27928_6_gram4_right_eq : splitChild? row27928Orientation.signs box27928_6_gram4_run0 0 0 1 9 (47214192550972) true = box27928_6_gram4_right := by decide +kernel

private def box27928_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram4_left.bind (run row27928Orientation.signs 3 0x619363b88691))).map Grid.toRows)
private def box27928_6_gram5_run0 : Option (Grid 12) := box27928_6_gram5_run0Rows.map Grid.ofRows
private theorem box27928_6_gram5_run0_eq : (box27928_6_gram4_left.bind (run row27928Orientation.signs 3 0x619363b88691)) = box27928_6_gram5_run0 := by decide +kernel

private theorem box27928_6_gram5_run : box27928_6_gram4_left.bind (run row27928Orientation.signs 3 0x619363b88691) = box27928_6_gram5_run0 :=
  box27928_6_gram5_run0_eq

def box27928_6_gram5 : Tree 12 := .close 3 0x619363b88691
private theorem box27928_6_gram5_checked : box27928_6_gram5.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27928_6_gram5_run (by decide +kernel)

private def box27928_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram4_right.bind (run row27928Orientation.signs 32 0x942042b7b28340918261326194a0b49021903210b398b986b9839083b65394a1a091809140919261b05194a0219063b8b398b986b186a186a08681938093b983b08394a18691a09180919261903160212190))).map Grid.toRows)
private def box27928_6_gram6_run0 : Option (Grid 12) := box27928_6_gram6_run0Rows.map Grid.ofRows
private theorem box27928_6_gram6_run0_eq : (box27928_6_gram4_right.bind (run row27928Orientation.signs 32 0x942042b7b28340918261326194a0b49021903210b398b986b9839083b65394a1a091809140919261b05194a0219063b8b398b986b186a186a08681938093b983b08394a18691a09180919261903160212190)) = box27928_6_gram6_run0 := by decide +kernel

private def box27928_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram6_run0.bind (run row27928Orientation.signs 9 0x942042b7b28340918261326194a0b4902190))).map Grid.toRows)
private def box27928_6_gram6_run32 : Option (Grid 12) := box27928_6_gram6_run32Rows.map Grid.ofRows
private theorem box27928_6_gram6_run32_eq : (box27928_6_gram6_run0.bind (run row27928Orientation.signs 9 0x942042b7b28340918261326194a0b4902190)) = box27928_6_gram6_run32 := by decide +kernel

private theorem box27928_6_gram6_run : box27928_6_gram4_right.bind (run row27928Orientation.signs 41 0x942042b7b28340918261326194a0b49021903210b398b986b9839083b65394a1a091809140919261b05194a0219063b8b398b986b186a186a08681938093b983b08394a18691a09180919261903160212190) = box27928_6_gram6_run32 :=
  run_from_eq row27928Orientation.signs 32 9 0x942042b7b28340918261326194a0b49021903210b398b986b9839083b65394a1a091809140919261b05194a0219063b8b398b986b186a186a08681938093b983b08394a18691a09180919261903160212190 box27928_6_gram6_run0_eq (box27928_6_gram6_run32_eq)

def box27928_6_gram6 : Tree 12 := .close 41 0x942042b7b28340918261326194a0b49021903210b398b986b9839083b65394a1a091809140919261b05194a0219063b8b398b986b186a186a08681938093b983b08394a18691a09180919261903160212190
private theorem box27928_6_gram6_checked : box27928_6_gram6.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box27928_6_gram6_run (by decide +kernel)

def box27928_6_gram4 : Tree 12 := .split 22 0xb698b398b986b983b698b398b986b983b698b398b986b983b698b398b983b398b986a1868163869150616031 1 9 (47214192550972) box27928_6_gram5 box27928_6_gram6
private theorem box27928_6_gram4_checked : box27928_6_gram4.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box27928_6_gram4_run box27928_6_gram4_left_eq box27928_6_gram4_right_eq box27928_6_gram5_checked box27928_6_gram6_checked

private theorem box27928_6_gram7_run : box27928_6_gram3_right.bind (run row27928Orientation.signs 0 0x0) = box27928_6_gram3_right :=
  run_from_zero row27928Orientation.signs 0 box27928_6_gram3_right

private def box27928_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram3_right 0 0 1 9 (47214192550972) false).map Grid.toRows)
private def box27928_6_gram7_left : Option (Grid 12) := box27928_6_gram7_leftRows.map Grid.ofRows
private theorem box27928_6_gram7_left_eq : splitChild? row27928Orientation.signs box27928_6_gram3_right 0 0 1 9 (47214192550972) false = box27928_6_gram7_left := by decide +kernel

private def box27928_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram3_right 0 0 1 9 (47214192550972) true).map Grid.toRows)
private def box27928_6_gram7_right : Option (Grid 12) := box27928_6_gram7_rightRows.map Grid.ofRows
private theorem box27928_6_gram7_right_eq : splitChild? row27928Orientation.signs box27928_6_gram3_right 0 0 1 9 (47214192550972) true = box27928_6_gram7_right := by decide +kernel

private def box27928_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram7_left.bind (run row27928Orientation.signs 12 0xb398b986b685b983908380918561b398b986819386912190))).map Grid.toRows)
private def box27928_6_gram8_run0 : Option (Grid 12) := box27928_6_gram8_run0Rows.map Grid.ofRows
private theorem box27928_6_gram8_run0_eq : (box27928_6_gram7_left.bind (run row27928Orientation.signs 12 0xb398b986b685b983908380918561b398b986819386912190)) = box27928_6_gram8_run0 := by decide +kernel

private theorem box27928_6_gram8_run : box27928_6_gram7_left.bind (run row27928Orientation.signs 12 0xb398b986b685b983908380918561b398b986819386912190) = box27928_6_gram8_run0 :=
  box27928_6_gram8_run0_eq

private def box27928_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram8_run0 0 0 1 6 (72704643707437) false).map Grid.toRows)
private def box27928_6_gram8_left : Option (Grid 12) := box27928_6_gram8_leftRows.map Grid.ofRows
private theorem box27928_6_gram8_left_eq : splitChild? row27928Orientation.signs box27928_6_gram8_run0 0 0 1 6 (72704643707437) false = box27928_6_gram8_left := by decide +kernel

private def box27928_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram8_run0 0 0 1 6 (72704643707437) true).map Grid.toRows)
private def box27928_6_gram8_right : Option (Grid 12) := box27928_6_gram8_rightRows.map Grid.ofRows
private theorem box27928_6_gram8_right_eq : splitChild? row27928Orientation.signs box27928_6_gram8_run0 0 0 1 6 (72704643707437) true = box27928_6_gram8_right := by decide +kernel

private def box27928_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram8_left.bind (run row27928Orientation.signs 32 0x42b7b28382914291b4903210b398b986b0a5ba93b9838163b65394a1a391a091326150616031219063b8b398ba96a196ba86b986b983b083b653869163919261))).map Grid.toRows)
private def box27928_6_gram9_run0 : Option (Grid 12) := box27928_6_gram9_run0Rows.map Grid.ofRows
private theorem box27928_6_gram9_run0_eq : (box27928_6_gram8_left.bind (run row27928Orientation.signs 32 0x42b7b28382914291b4903210b398b986b0a5ba93b9838163b65394a1a391a091326150616031219063b8b398ba96a196ba86b986b983b083b653869163919261)) = box27928_6_gram9_run0 := by decide +kernel

private theorem box27928_6_gram9_run : box27928_6_gram8_left.bind (run row27928Orientation.signs 32 0x42b7b28382914291b4903210b398b986b0a5ba93b9838163b65394a1a391a091326150616031219063b8b398ba96a196ba86b986b983b083b653869163919261) = box27928_6_gram9_run0 :=
  box27928_6_gram9_run0_eq

def box27928_6_gram9 : Tree 12 := .close 32 0x42b7b28382914291b4903210b398b986b0a5ba93b9838163b65394a1a391a091326150616031219063b8b398ba96a196ba86b986b983b083b653869163919261
private theorem box27928_6_gram9_checked : box27928_6_gram9.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box27928_6_gram9_run (by decide +kernel)

private def box27928_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram8_right.bind (run row27928Orientation.signs 32 0xb398b986b186b983b061b698b398b986b186b983b698b398b983b398b986b983b653b398b986b983b653b398b986b983b65394a15361a031603163b8b398a196b986b165b983b083b6538691))).map Grid.toRows)
private def box27928_6_gram10_run0 : Option (Grid 12) := box27928_6_gram10_run0Rows.map Grid.ofRows
private theorem box27928_6_gram10_run0_eq : (box27928_6_gram8_right.bind (run row27928Orientation.signs 32 0xb398b986b186b983b061b698b398b986b186b983b698b398b983b398b986b983b653b398b986b983b653b398b986b983b65394a15361a031603163b8b398a196b986b165b983b083b6538691)) = box27928_6_gram10_run0 := by decide +kernel

private def box27928_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram10_run0.bind (run row27928Orientation.signs 6 0xb398b986b186b983b061b698))).map Grid.toRows)
private def box27928_6_gram10_run32 : Option (Grid 12) := box27928_6_gram10_run32Rows.map Grid.ofRows
private theorem box27928_6_gram10_run32_eq : (box27928_6_gram10_run0.bind (run row27928Orientation.signs 6 0xb398b986b186b983b061b698)) = box27928_6_gram10_run32 := by decide +kernel

private theorem box27928_6_gram10_run : box27928_6_gram8_right.bind (run row27928Orientation.signs 38 0xb398b986b186b983b061b698b398b986b186b983b698b398b983b398b986b983b653b398b986b983b653b398b986b983b65394a15361a031603163b8b398a196b986b165b983b083b6538691) = box27928_6_gram10_run32 :=
  run_from_eq row27928Orientation.signs 32 6 0xb398b986b186b983b061b698b398b986b186b983b698b398b983b398b986b983b653b398b986b983b653b398b986b983b65394a15361a031603163b8b398a196b986b165b983b083b6538691 box27928_6_gram10_run0_eq (box27928_6_gram10_run32_eq)

private def box27928_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram10_run32 0 0 1 9 (35867509916922) false).map Grid.toRows)
private def box27928_6_gram10_left : Option (Grid 12) := box27928_6_gram10_leftRows.map Grid.ofRows
private theorem box27928_6_gram10_left_eq : splitChild? row27928Orientation.signs box27928_6_gram10_run32 0 0 1 9 (35867509916922) false = box27928_6_gram10_left := by decide +kernel

private def box27928_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram10_run32 0 0 1 9 (35867509916922) true).map Grid.toRows)
private def box27928_6_gram10_right : Option (Grid 12) := box27928_6_gram10_rightRows.map Grid.ofRows
private theorem box27928_6_gram10_right_eq : splitChild? row27928Orientation.signs box27928_6_gram10_run32 0 0 1 9 (35867509916922) true = box27928_6_gram10_right := by decide +kernel

private def box27928_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram10_left.bind (run row27928Orientation.signs 28 0xb274b472b491b291429194a02190b19842b7b196b986b2748193b983b283b6538691b4916391829142913291a091409192619031b4902190))).map Grid.toRows)
private def box27928_6_gram11_run0 : Option (Grid 12) := box27928_6_gram11_run0Rows.map Grid.ofRows
private theorem box27928_6_gram11_run0_eq : (box27928_6_gram10_left.bind (run row27928Orientation.signs 28 0xb274b472b491b291429194a02190b19842b7b196b986b2748193b983b283b6538691b4916391829142913291a091409192619031b4902190)) = box27928_6_gram11_run0 := by decide +kernel

private theorem box27928_6_gram11_run : box27928_6_gram10_left.bind (run row27928Orientation.signs 28 0xb274b472b491b291429194a02190b19842b7b196b986b2748193b983b283b6538691b4916391829142913291a091409192619031b4902190) = box27928_6_gram11_run0 :=
  box27928_6_gram11_run0_eq

def box27928_6_gram11 : Tree 12 := .close 28 0xb274b472b491b291429194a02190b19842b7b196b986b2748193b983b283b6538691b4916391829142913291a091409192619031b4902190
private theorem box27928_6_gram11_checked : box27928_6_gram11.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27928_6_gram11_run (by decide +kernel)

private def box27928_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram10_right.bind (run row27928Orientation.signs 12 0x42b7b283829142913291926194a0b4902190a09140919031))).map Grid.toRows)
private def box27928_6_gram12_run0 : Option (Grid 12) := box27928_6_gram12_run0Rows.map Grid.ofRows
private theorem box27928_6_gram12_run0_eq : (box27928_6_gram10_right.bind (run row27928Orientation.signs 12 0x42b7b283829142913291926194a0b4902190a09140919031)) = box27928_6_gram12_run0 := by decide +kernel

private theorem box27928_6_gram12_run : box27928_6_gram10_right.bind (run row27928Orientation.signs 12 0x42b7b283829142913291926194a0b4902190a09140919031) = box27928_6_gram12_run0 :=
  box27928_6_gram12_run0_eq

def box27928_6_gram12 : Tree 12 := .close 12 0x42b7b283829142913291926194a0b4902190a09140919031
private theorem box27928_6_gram12_checked : box27928_6_gram12.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box27928_6_gram12_run (by decide +kernel)

def box27928_6_gram10 : Tree 12 := .split 38 0xb398b986b186b983b061b698b398b986b186b983b698b398b983b398b986b983b653b398b986b983b653b398b986b983b65394a15361a031603163b8b398a196b986b165b983b083b6538691 1 9 (35867509916922) box27928_6_gram11 box27928_6_gram12
private theorem box27928_6_gram10_checked : box27928_6_gram10.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box27928_6_gram10_run box27928_6_gram10_left_eq box27928_6_gram10_right_eq box27928_6_gram11_checked box27928_6_gram12_checked

def box27928_6_gram8 : Tree 12 := .split 12 0xb398b986b685b983908380918561b398b986819386912190 1 6 (72704643707437) box27928_6_gram9 box27928_6_gram10
private theorem box27928_6_gram8_checked : box27928_6_gram8.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box27928_6_gram8_run box27928_6_gram8_left_eq box27928_6_gram8_right_eq box27928_6_gram9_checked box27928_6_gram10_checked

private def box27928_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram7_right.bind (run row27928Orientation.signs 28 0x8493908343918091409194a09083a062a0918091a296b08390836083a06294a18691a2918091926195212190a19681936091526190312190))).map Grid.toRows)
private def box27928_6_gram13_run0 : Option (Grid 12) := box27928_6_gram13_run0Rows.map Grid.ofRows
private theorem box27928_6_gram13_run0_eq : (box27928_6_gram7_right.bind (run row27928Orientation.signs 28 0x8493908343918091409194a09083a062a0918091a296b08390836083a06294a18691a2918091926195212190a19681936091526190312190)) = box27928_6_gram13_run0 := by decide +kernel

private theorem box27928_6_gram13_run : box27928_6_gram7_right.bind (run row27928Orientation.signs 28 0x8493908343918091409194a09083a062a0918091a296b08390836083a06294a18691a2918091926195212190a19681936091526190312190) = box27928_6_gram13_run0 :=
  box27928_6_gram13_run0_eq

private def box27928_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram13_run0 0 0 1 6 (72704643707437) false).map Grid.toRows)
private def box27928_6_gram13_left : Option (Grid 12) := box27928_6_gram13_leftRows.map Grid.ofRows
private theorem box27928_6_gram13_left_eq : splitChild? row27928Orientation.signs box27928_6_gram13_run0 0 0 1 6 (72704643707437) false = box27928_6_gram13_left := by decide +kernel

private def box27928_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram13_run0 0 0 1 6 (72704643707437) true).map Grid.toRows)
private def box27928_6_gram13_right : Option (Grid 12) := box27928_6_gram13_rightRows.map Grid.ofRows
private theorem box27928_6_gram13_right_eq : splitChild? row27928Orientation.signs box27928_6_gram13_run0 0 0 1 6 (72704643707437) true = box27928_6_gram13_right := by decide +kernel

private def box27928_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram13_left.bind (run row27928Orientation.signs 32 0xb9424291942192402130942032b842b7b274b983b283b47242914091b490942032b8b39842b7b986b695b274b983b28342914091b05194a0b490b39842b7b986b186b695b9834091b05194a0b4903210b398b986b186b695b983b28382914091b05194a021903210b398b986b186b695b9834091926194a0b398b986b695b9833291a0914091506194a02190b398a196b986b685a06286916091409195618561603194a0))).map Grid.toRows)
private def box27928_6_gram14_run0 : Option (Grid 12) := box27928_6_gram14_run0Rows.map Grid.ofRows
private theorem box27928_6_gram14_run0_eq : (box27928_6_gram13_left.bind (run row27928Orientation.signs 32 0xb9424291942192402130942032b842b7b274b983b283b47242914091b490942032b8b39842b7b986b695b274b983b28342914091b05194a0b490b39842b7b986b186b695b9834091b05194a0b4903210b398b986b186b695b983b28382914091b05194a021903210b398b986b186b695b9834091926194a0b398b986b695b9833291a0914091506194a02190b398a196b986b685a06286916091409195618561603194a0)) = box27928_6_gram14_run0 := by decide +kernel

private def box27928_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram14_run0.bind (run row27928Orientation.signs 32 0xb9424291942192402130942032b842b7b274b983b283b47242914091b490942032b8b39842b7b986b695b274b983b28342914091b05194a0b490b39842b7b986b186b695b9834091b05194a0b4903210b398b986b186b695b983b28382914091b05194a0))).map Grid.toRows)
private def box27928_6_gram14_run32 : Option (Grid 12) := box27928_6_gram14_run32Rows.map Grid.ofRows
private theorem box27928_6_gram14_run32_eq : (box27928_6_gram14_run0.bind (run row27928Orientation.signs 32 0xb9424291942192402130942032b842b7b274b983b283b47242914091b490942032b8b39842b7b986b695b274b983b28342914091b05194a0b490b39842b7b986b186b695b9834091b05194a0b4903210b398b986b186b695b983b28382914091b05194a0)) = box27928_6_gram14_run32 := by decide +kernel

private def box27928_6_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram14_run32.bind (run row27928Orientation.signs 18 0xb9424291942192402130942032b842b7b274b983b283b47242914091b490942032b8b398))).map Grid.toRows)
private def box27928_6_gram14_run64 : Option (Grid 12) := box27928_6_gram14_run64Rows.map Grid.ofRows
private theorem box27928_6_gram14_run64_eq : (box27928_6_gram14_run32.bind (run row27928Orientation.signs 18 0xb9424291942192402130942032b842b7b274b983b283b47242914091b490942032b8b398)) = box27928_6_gram14_run64 := by decide +kernel

private theorem box27928_6_gram14_run : box27928_6_gram13_left.bind (run row27928Orientation.signs 82 0xb9424291942192402130942032b842b7b274b983b283b47242914091b490942032b8b39842b7b986b695b274b983b28342914091b05194a0b490b39842b7b986b186b695b9834091b05194a0b4903210b398b986b186b695b983b28382914091b05194a021903210b398b986b186b695b9834091926194a0b398b986b695b9833291a0914091506194a02190b398a196b986b685a06286916091409195618561603194a0) = box27928_6_gram14_run64 :=
  run_from_eq row27928Orientation.signs 32 50 0xb9424291942192402130942032b842b7b274b983b283b47242914091b490942032b8b39842b7b986b695b274b983b28342914091b05194a0b490b39842b7b986b186b695b9834091b05194a0b4903210b398b986b186b695b983b28382914091b05194a021903210b398b986b186b695b9834091926194a0b398b986b695b9833291a0914091506194a02190b398a196b986b685a06286916091409195618561603194a0 box27928_6_gram14_run0_eq (run_from_eq row27928Orientation.signs 32 18 0xb9424291942192402130942032b842b7b274b983b283b47242914091b490942032b8b39842b7b986b695b274b983b28342914091b05194a0b490b39842b7b986b186b695b9834091b05194a0b4903210b398b986b186b695b983b28382914091b05194a0 box27928_6_gram14_run32_eq (box27928_6_gram14_run64_eq))

def box27928_6_gram14 : Tree 12 := .close 82 0xb9424291942192402130942032b842b7b274b983b283b47242914091b490942032b8b39842b7b986b695b274b983b28342914091b05194a0b490b39842b7b986b186b695b9834091b05194a0b4903210b398b986b186b695b983b28382914091b05194a021903210b398b986b186b695b9834091926194a0b398b986b695b9833291a0914091506194a02190b398a196b986b685a06286916091409195618561603194a0
private theorem box27928_6_gram14_checked : box27928_6_gram14.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box27928_6_gram14_run (by decide +kernel)

private def box27928_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram13_right.bind (run row27928Orientation.signs 13 0x94a0a062409194a0a296a196a0626091409185619261603194a0))).map Grid.toRows)
private def box27928_6_gram15_run0 : Option (Grid 12) := box27928_6_gram15_run0Rows.map Grid.ofRows
private theorem box27928_6_gram15_run0_eq : (box27928_6_gram13_right.bind (run row27928Orientation.signs 13 0x94a0a062409194a0a296a196a0626091409185619261603194a0)) = box27928_6_gram15_run0 := by decide +kernel

private theorem box27928_6_gram15_run : box27928_6_gram13_right.bind (run row27928Orientation.signs 13 0x94a0a062409194a0a296a196a0626091409185619261603194a0) = box27928_6_gram15_run0 :=
  box27928_6_gram15_run0_eq

private def box27928_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram15_run0 0 0 1 9 (58560875185022) false).map Grid.toRows)
private def box27928_6_gram15_left : Option (Grid 12) := box27928_6_gram15_leftRows.map Grid.ofRows
private theorem box27928_6_gram15_left_eq : splitChild? row27928Orientation.signs box27928_6_gram15_run0 0 0 1 9 (58560875185022) false = box27928_6_gram15_left := by decide +kernel

private def box27928_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram15_run0 0 0 1 9 (58560875185022) true).map Grid.toRows)
private def box27928_6_gram15_right : Option (Grid 12) := box27928_6_gram15_rightRows.map Grid.ofRows
private theorem box27928_6_gram15_right_eq : splitChild? row27928Orientation.signs box27928_6_gram15_run0 0 0 1 9 (58560875185022) true = box27928_6_gram15_right := by decide +kernel

private def box27928_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram15_left.bind (run row27928Orientation.signs 24 0x42b74287b4868764b283b6538472764284916491829142913291536194a02190b386b685819386916391409192619031))).map Grid.toRows)
private def box27928_6_gram16_run0 : Option (Grid 12) := box27928_6_gram16_run0Rows.map Grid.ofRows
private theorem box27928_6_gram16_run0_eq : (box27928_6_gram15_left.bind (run row27928Orientation.signs 24 0x42b74287b4868764b283b6538472764284916491829142913291536194a02190b386b685819386916391409192619031)) = box27928_6_gram16_run0 := by decide +kernel

private theorem box27928_6_gram16_run : box27928_6_gram15_left.bind (run row27928Orientation.signs 24 0x42b74287b4868764b283b6538472764284916491829142913291536194a02190b386b685819386916391409192619031) = box27928_6_gram16_run0 :=
  box27928_6_gram16_run0_eq

def box27928_6_gram16 : Tree 12 := .close 24 0x42b74287b4868764b283b6538472764284916491829142913291536194a02190b386b685819386916391409192619031
private theorem box27928_6_gram16_checked : box27928_6_gram16.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box27928_6_gram16_run (by decide +kernel)

private def box27928_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram15_right.bind (run row27928Orientation.signs 32 0x81748764716471927182847297428742873276328691849164918291429192613261974194a02190736481937382847273627642649163914391829142913291a09140919261326190312190))).map Grid.toRows)
private def box27928_6_gram17_run0 : Option (Grid 12) := box27928_6_gram17_run0Rows.map Grid.ofRows
private theorem box27928_6_gram17_run0_eq : (box27928_6_gram15_right.bind (run row27928Orientation.signs 32 0x81748764716471927182847297428742873276328691849164918291429192613261974194a02190736481937382847273627642649163914391829142913291a09140919261326190312190)) = box27928_6_gram17_run0 := by decide +kernel

private def box27928_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram17_run0.bind (run row27928Orientation.signs 6 0x817487647164719271828472))).map Grid.toRows)
private def box27928_6_gram17_run32 : Option (Grid 12) := box27928_6_gram17_run32Rows.map Grid.ofRows
private theorem box27928_6_gram17_run32_eq : (box27928_6_gram17_run0.bind (run row27928Orientation.signs 6 0x817487647164719271828472)) = box27928_6_gram17_run32 := by decide +kernel

private theorem box27928_6_gram17_run : box27928_6_gram15_right.bind (run row27928Orientation.signs 38 0x81748764716471927182847297428742873276328691849164918291429192613261974194a02190736481937382847273627642649163914391829142913291a09140919261326190312190) = box27928_6_gram17_run32 :=
  run_from_eq row27928Orientation.signs 32 6 0x81748764716471927182847297428742873276328691849164918291429192613261974194a02190736481937382847273627642649163914391829142913291a09140919261326190312190 box27928_6_gram17_run0_eq (box27928_6_gram17_run32_eq)

def box27928_6_gram17 : Tree 12 := .close 38 0x81748764716471927182847297428742873276328691849164918291429192613261974194a02190736481937382847273627642649163914391829142913291a09140919261326190312190
private theorem box27928_6_gram17_checked : box27928_6_gram17.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box27928_6_gram17_run (by decide +kernel)

def box27928_6_gram15 : Tree 12 := .split 13 0x94a0a062409194a0a296a196a0626091409185619261603194a0 1 9 (58560875185022) box27928_6_gram16 box27928_6_gram17
private theorem box27928_6_gram15_checked : box27928_6_gram15.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box27928_6_gram15_run box27928_6_gram15_left_eq box27928_6_gram15_right_eq box27928_6_gram16_checked box27928_6_gram17_checked

def box27928_6_gram13 : Tree 12 := .split 28 0x8493908343918091409194a09083a062a0918091a296b08390836083a06294a18691a2918091926195212190a19681936091526190312190 1 6 (72704643707437) box27928_6_gram14 box27928_6_gram15
private theorem box27928_6_gram13_checked : box27928_6_gram13.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box27928_6_gram13_run box27928_6_gram13_left_eq box27928_6_gram13_right_eq box27928_6_gram14_checked box27928_6_gram15_checked

def box27928_6_gram7 : Tree 12 := .split 0 0x0 1 9 (47214192550972) box27928_6_gram8 box27928_6_gram13
private theorem box27928_6_gram7_checked : box27928_6_gram7.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box27928_6_gram7_run box27928_6_gram7_left_eq box27928_6_gram7_right_eq box27928_6_gram8_checked box27928_6_gram13_checked

def box27928_6_gram3 : Tree 12 := .split 0 0x0 1 6 (55157798500284) box27928_6_gram4 box27928_6_gram7
private theorem box27928_6_gram3_checked : box27928_6_gram3.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box27928_6_gram3_run box27928_6_gram3_left_eq box27928_6_gram3_right_eq box27928_6_gram4_checked box27928_6_gram7_checked

private def box27928_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram2_right.bind (run row27928Orientation.signs 1 0x9031))).map Grid.toRows)
private def box27928_6_gram18_run0 : Option (Grid 12) := box27928_6_gram18_run0Rows.map Grid.ofRows
private theorem box27928_6_gram18_run0_eq : (box27928_6_gram2_right.bind (run row27928Orientation.signs 1 0x9031)) = box27928_6_gram18_run0 := by decide +kernel

private theorem box27928_6_gram18_run : box27928_6_gram2_right.bind (run row27928Orientation.signs 1 0x9031) = box27928_6_gram18_run0 :=
  box27928_6_gram18_run0_eq

private def box27928_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram18_run0 0 0 1 6 (55157798500284) false).map Grid.toRows)
private def box27928_6_gram18_left : Option (Grid 12) := box27928_6_gram18_leftRows.map Grid.ofRows
private theorem box27928_6_gram18_left_eq : splitChild? row27928Orientation.signs box27928_6_gram18_run0 0 0 1 6 (55157798500284) false = box27928_6_gram18_left := by decide +kernel

private def box27928_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram18_run0 0 0 1 6 (55157798500284) true).map Grid.toRows)
private def box27928_6_gram18_right : Option (Grid 12) := box27928_6_gram18_rightRows.map Grid.ofRows
private theorem box27928_6_gram18_right_eq : splitChild? row27928Orientation.signs box27928_6_gram18_run0 0 0 1 6 (55157798500284) true = box27928_6_gram18_right := by decide +kernel

private theorem box27928_6_gram19_run : box27928_6_gram18_left.bind (run row27928Orientation.signs 0 0x0) = box27928_6_gram18_left :=
  run_from_zero row27928Orientation.signs 0 box27928_6_gram18_left

private def box27928_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram18_left 0 0 1 9 (92600923087172) false).map Grid.toRows)
private def box27928_6_gram19_left : Option (Grid 12) := box27928_6_gram19_leftRows.map Grid.ofRows
private theorem box27928_6_gram19_left_eq : splitChild? row27928Orientation.signs box27928_6_gram18_left 0 0 1 9 (92600923087172) false = box27928_6_gram19_left := by decide +kernel

private def box27928_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram18_left 0 0 1 9 (92600923087172) true).map Grid.toRows)
private def box27928_6_gram19_right : Option (Grid 12) := box27928_6_gram19_rightRows.map Grid.ofRows
private theorem box27928_6_gram19_right_eq : splitChild? row27928Orientation.signs box27928_6_gram18_left 0 0 1 9 (92600923087172) true = box27928_6_gram19_right := by decide +kernel

private def box27928_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram19_left.bind (run row27928Orientation.signs 20 0x409194a0409194a0409194a0321094a18691a091a08185312190a196a0968193b083809160919031))).map Grid.toRows)
private def box27928_6_gram20_run0 : Option (Grid 12) := box27928_6_gram20_run0Rows.map Grid.ofRows
private theorem box27928_6_gram20_run0_eq : (box27928_6_gram19_left.bind (run row27928Orientation.signs 20 0x409194a0409194a0409194a0321094a18691a091a08185312190a196a0968193b083809160919031)) = box27928_6_gram20_run0 := by decide +kernel

private theorem box27928_6_gram20_run : box27928_6_gram19_left.bind (run row27928Orientation.signs 20 0x409194a0409194a0409194a0321094a18691a091a08185312190a196a0968193b083809160919031) = box27928_6_gram20_run0 :=
  box27928_6_gram20_run0_eq

private def box27928_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram20_run0 0 0 1 6 (37610953293131) false).map Grid.toRows)
private def box27928_6_gram20_left : Option (Grid 12) := box27928_6_gram20_leftRows.map Grid.ofRows
private theorem box27928_6_gram20_left_eq : splitChild? row27928Orientation.signs box27928_6_gram20_run0 0 0 1 6 (37610953293131) false = box27928_6_gram20_left := by decide +kernel

private def box27928_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram20_run0 0 0 1 6 (37610953293131) true).map Grid.toRows)
private def box27928_6_gram20_right : Option (Grid 12) := box27928_6_gram20_rightRows.map Grid.ofRows
private theorem box27928_6_gram20_right_eq : splitChild? row27928Orientation.signs box27928_6_gram20_run0 0 0 1 6 (37610953293131) true = box27928_6_gram20_right := by decide +kernel

private def box27928_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram20_left.bind (run row27928Orientation.signs 32 0xb094b983b043b4724391b25194a0b49042902190b39842b7b186b983b283b6533291a0914091926182615261a03194a0b4902190b94063b8b398a396a196b986a386b685b065b653a06286916391a291856153619261506163516031602194a0))).map Grid.toRows)
private def box27928_6_gram21_run0 : Option (Grid 12) := box27928_6_gram21_run0Rows.map Grid.ofRows
private theorem box27928_6_gram21_run0_eq : (box27928_6_gram20_left.bind (run row27928Orientation.signs 32 0xb094b983b043b4724391b25194a0b49042902190b39842b7b186b983b283b6533291a0914091926182615261a03194a0b4902190b94063b8b398a396a196b986a386b685b065b653a06286916391a291856153619261506163516031602194a0)) = box27928_6_gram21_run0 := by decide +kernel

private def box27928_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram21_run0.bind (run row27928Orientation.signs 16 0xb094b983b043b4724391b25194a0b49042902190b39842b7b186b983b283b653))).map Grid.toRows)
private def box27928_6_gram21_run32 : Option (Grid 12) := box27928_6_gram21_run32Rows.map Grid.ofRows
private theorem box27928_6_gram21_run32_eq : (box27928_6_gram21_run0.bind (run row27928Orientation.signs 16 0xb094b983b043b4724391b25194a0b49042902190b39842b7b186b983b283b653)) = box27928_6_gram21_run32 := by decide +kernel

private theorem box27928_6_gram21_run : box27928_6_gram20_left.bind (run row27928Orientation.signs 48 0xb094b983b043b4724391b25194a0b49042902190b39842b7b186b983b283b6533291a0914091926182615261a03194a0b4902190b94063b8b398a396a196b986a386b685b065b653a06286916391a291856153619261506163516031602194a0) = box27928_6_gram21_run32 :=
  run_from_eq row27928Orientation.signs 32 16 0xb094b983b043b4724391b25194a0b49042902190b39842b7b186b983b283b6533291a0914091926182615261a03194a0b4902190b94063b8b398a396a196b986a386b685b065b653a06286916391a291856153619261506163516031602194a0 box27928_6_gram21_run0_eq (box27928_6_gram21_run32_eq)

def box27928_6_gram21 : Tree 12 := .close 48 0xb094b983b043b4724391b25194a0b49042902190b39842b7b186b983b283b6533291a0914091926182615261a03194a0b4902190b94063b8b398a396a196b986a386b685b065b653a06286916391a291856153619261506163516031602194a0
private theorem box27928_6_gram21_checked : box27928_6_gram21.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box27928_6_gram21_run (by decide +kernel)

private def box27928_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram20_right.bind (run row27928Orientation.signs 32 0x942042b7b2833291b4903210b398b983b940b398b983b05194a02190b940b182a0624091b38192618261b251b051602194a02190a296b283b182a062a2913291a091409182615061b25160316021a16286916391a2919261526194a0))).map Grid.toRows)
private def box27928_6_gram22_run0 : Option (Grid 12) := box27928_6_gram22_run0Rows.map Grid.ofRows
private theorem box27928_6_gram22_run0_eq : (box27928_6_gram20_right.bind (run row27928Orientation.signs 32 0x942042b7b2833291b4903210b398b983b940b398b983b05194a02190b940b182a0624091b38192618261b251b051602194a02190a296b283b182a062a2913291a091409182615061b25160316021a16286916391a2919261526194a0)) = box27928_6_gram22_run0 := by decide +kernel

private def box27928_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram22_run0.bind (run row27928Orientation.signs 14 0x942042b7b2833291b4903210b398b983b940b398b983b05194a02190))).map Grid.toRows)
private def box27928_6_gram22_run32 : Option (Grid 12) := box27928_6_gram22_run32Rows.map Grid.ofRows
private theorem box27928_6_gram22_run32_eq : (box27928_6_gram22_run0.bind (run row27928Orientation.signs 14 0x942042b7b2833291b4903210b398b983b940b398b983b05194a02190)) = box27928_6_gram22_run32 := by decide +kernel

private theorem box27928_6_gram22_run : box27928_6_gram20_right.bind (run row27928Orientation.signs 46 0x942042b7b2833291b4903210b398b983b940b398b983b05194a02190b940b182a0624091b38192618261b251b051602194a02190a296b283b182a062a2913291a091409182615061b25160316021a16286916391a2919261526194a0) = box27928_6_gram22_run32 :=
  run_from_eq row27928Orientation.signs 32 14 0x942042b7b2833291b4903210b398b983b940b398b983b05194a02190b940b182a0624091b38192618261b251b051602194a02190a296b283b182a062a2913291a091409182615061b25160316021a16286916391a2919261526194a0 box27928_6_gram22_run0_eq (box27928_6_gram22_run32_eq)

def box27928_6_gram22 : Tree 12 := .close 46 0x942042b7b2833291b4903210b398b983b940b398b983b05194a02190b940b182a0624091b38192618261b251b051602194a02190a296b283b182a062a2913291a091409182615061b25160316021a16286916391a2919261526194a0
private theorem box27928_6_gram22_checked : box27928_6_gram22.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box27928_6_gram22_run (by decide +kernel)

def box27928_6_gram20 : Tree 12 := .split 20 0x409194a0409194a0409194a0321094a18691a091a08185312190a196a0968193b083809160919031 1 6 (37610953293131) box27928_6_gram21 box27928_6_gram22
private theorem box27928_6_gram20_checked : box27928_6_gram20.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box27928_6_gram20_run box27928_6_gram20_left_eq box27928_6_gram20_right_eq box27928_6_gram21_checked box27928_6_gram22_checked

private def box27928_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram19_right.bind (run row27928Orientation.signs 29 0x2130a062329121303210a29684934391329140919231602194a021303210a062a2913291a091a0812190a196a096819380916091903160212190))).map Grid.toRows)
private def box27928_6_gram23_run0 : Option (Grid 12) := box27928_6_gram23_run0Rows.map Grid.ofRows
private theorem box27928_6_gram23_run0_eq : (box27928_6_gram19_right.bind (run row27928Orientation.signs 29 0x2130a062329121303210a29684934391329140919231602194a021303210a062a2913291a091a0812190a196a096819380916091903160212190)) = box27928_6_gram23_run0 := by decide +kernel

private theorem box27928_6_gram23_run : box27928_6_gram19_right.bind (run row27928Orientation.signs 29 0x2130a062329121303210a29684934391329140919231602194a021303210a062a2913291a091a0812190a196a096819380916091903160212190) = box27928_6_gram23_run0 :=
  box27928_6_gram23_run0_eq

private def box27928_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram23_run0 0 0 1 6 (37610953293131) false).map Grid.toRows)
private def box27928_6_gram23_left : Option (Grid 12) := box27928_6_gram23_leftRows.map Grid.ofRows
private theorem box27928_6_gram23_left_eq : splitChild? row27928Orientation.signs box27928_6_gram23_run0 0 0 1 6 (37610953293131) false = box27928_6_gram23_left := by decide +kernel

private def box27928_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram23_run0 0 0 1 6 (37610953293131) true).map Grid.toRows)
private def box27928_6_gram23_right : Option (Grid 12) := box27928_6_gram23_rightRows.map Grid.ofRows
private theorem box27928_6_gram23_right_eq : splitChild? row27928Orientation.signs box27928_6_gram23_run0 0 0 1 6 (37610953293131) true = box27928_6_gram23_right := by decide +kernel

private def box27928_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram23_left.bind (run row27928Orientation.signs 2 0x61936351))).map Grid.toRows)
private def box27928_6_gram24_run0 : Option (Grid 12) := box27928_6_gram24_run0Rows.map Grid.ofRows
private theorem box27928_6_gram24_run0_eq : (box27928_6_gram23_left.bind (run row27928Orientation.signs 2 0x61936351)) = box27928_6_gram24_run0 := by decide +kernel

private theorem box27928_6_gram24_run : box27928_6_gram23_left.bind (run row27928Orientation.signs 2 0x61936351) = box27928_6_gram24_run0 :=
  box27928_6_gram24_run0_eq

def box27928_6_gram24 : Tree 12 := .close 2 0x61936351
private theorem box27928_6_gram24_checked : box27928_6_gram24.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box27928_6_gram24_run (by decide +kernel)

private def box27928_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram23_right.bind (run row27928Orientation.signs 32 0x428782748491829142919481872194a02130321084b7716471828732763264913291b4514051543194a02130321071a473647382b182a762a162a06276426491439182914291329192618261b25140515431602194a0429021303210a296b182a06243918291329192618261b25140515431602194a0213073203210a296a0628691639143913291609154614361926152615061602194a021303210))).map Grid.toRows)
private def box27928_6_gram25_run0 : Option (Grid 12) := box27928_6_gram25_run0Rows.map Grid.ofRows
private theorem box27928_6_gram25_run0_eq : (box27928_6_gram23_right.bind (run row27928Orientation.signs 32 0x428782748491829142919481872194a02130321084b7716471828732763264913291b4514051543194a02130321071a473647382b182a762a162a06276426491439182914291329192618261b25140515431602194a0429021303210a296b182a06243918291329192618261b25140515431602194a0213073203210a296a0628691639143913291609154614361926152615061602194a021303210)) = box27928_6_gram25_run0 := by decide +kernel

private def box27928_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram25_run0.bind (run row27928Orientation.signs 32 0x428782748491829142919481872194a02130321084b7716471828732763264913291b4514051543194a02130321071a473647382b182a762a162a06276426491439182914291329192618261b25140515431602194a0429021303210))).map Grid.toRows)
private def box27928_6_gram25_run32 : Option (Grid 12) := box27928_6_gram25_run32Rows.map Grid.ofRows
private theorem box27928_6_gram25_run32_eq : (box27928_6_gram25_run0.bind (run row27928Orientation.signs 32 0x428782748491829142919481872194a02130321084b7716471828732763264913291b4514051543194a02130321071a473647382b182a762a162a06276426491439182914291329192618261b25140515431602194a0429021303210)) = box27928_6_gram25_run32 := by decide +kernel

private def box27928_6_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram25_run32.bind (run row27928Orientation.signs 14 0x428782748491829142919481872194a02130321084b7716471828732))).map Grid.toRows)
private def box27928_6_gram25_run64 : Option (Grid 12) := box27928_6_gram25_run64Rows.map Grid.ofRows
private theorem box27928_6_gram25_run64_eq : (box27928_6_gram25_run32.bind (run row27928Orientation.signs 14 0x428782748491829142919481872194a02130321084b7716471828732)) = box27928_6_gram25_run64 := by decide +kernel

private theorem box27928_6_gram25_run : box27928_6_gram23_right.bind (run row27928Orientation.signs 78 0x428782748491829142919481872194a02130321084b7716471828732763264913291b4514051543194a02130321071a473647382b182a762a162a06276426491439182914291329192618261b25140515431602194a0429021303210a296b182a06243918291329192618261b25140515431602194a0213073203210a296a0628691639143913291609154614361926152615061602194a021303210) = box27928_6_gram25_run64 :=
  run_from_eq row27928Orientation.signs 32 46 0x428782748491829142919481872194a02130321084b7716471828732763264913291b4514051543194a02130321071a473647382b182a762a162a06276426491439182914291329192618261b25140515431602194a0429021303210a296b182a06243918291329192618261b25140515431602194a0213073203210a296a0628691639143913291609154614361926152615061602194a021303210 box27928_6_gram25_run0_eq (run_from_eq row27928Orientation.signs 32 14 0x428782748491829142919481872194a02130321084b7716471828732763264913291b4514051543194a02130321071a473647382b182a762a162a06276426491439182914291329192618261b25140515431602194a0429021303210 box27928_6_gram25_run32_eq (box27928_6_gram25_run64_eq))

def box27928_6_gram25 : Tree 12 := .close 78 0x428782748491829142919481872194a02130321084b7716471828732763264913291b4514051543194a02130321071a473647382b182a762a162a06276426491439182914291329192618261b25140515431602194a0429021303210a296b182a06243918291329192618261b25140515431602194a0213073203210a296a0628691639143913291609154614361926152615061602194a021303210
private theorem box27928_6_gram25_checked : box27928_6_gram25.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box27928_6_gram25_run (by decide +kernel)

def box27928_6_gram23 : Tree 12 := .split 29 0x2130a062329121303210a29684934391329140919231602194a021303210a062a2913291a091a0812190a196a096819380916091903160212190 1 6 (37610953293131) box27928_6_gram24 box27928_6_gram25
private theorem box27928_6_gram23_checked : box27928_6_gram23.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box27928_6_gram23_run box27928_6_gram23_left_eq box27928_6_gram23_right_eq box27928_6_gram24_checked box27928_6_gram25_checked

def box27928_6_gram19 : Tree 12 := .split 0 0x0 1 9 (92600923087172) box27928_6_gram20 box27928_6_gram23
private theorem box27928_6_gram19_checked : box27928_6_gram19.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box27928_6_gram19_run box27928_6_gram19_left_eq box27928_6_gram19_right_eq box27928_6_gram20_checked box27928_6_gram23_checked

private def box27928_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram18_right.bind (run row27928Orientation.signs 2 0xa1966031))).map Grid.toRows)
private def box27928_6_gram26_run0 : Option (Grid 12) := box27928_6_gram26_run0Rows.map Grid.ofRows
private theorem box27928_6_gram26_run0_eq : (box27928_6_gram18_right.bind (run row27928Orientation.signs 2 0xa1966031)) = box27928_6_gram26_run0 := by decide +kernel

private theorem box27928_6_gram26_run : box27928_6_gram18_right.bind (run row27928Orientation.signs 2 0xa1966031) = box27928_6_gram26_run0 :=
  box27928_6_gram26_run0_eq

private def box27928_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram26_run0 0 0 1 9 (92600923087172) false).map Grid.toRows)
private def box27928_6_gram26_left : Option (Grid 12) := box27928_6_gram26_leftRows.map Grid.ofRows
private theorem box27928_6_gram26_left_eq : splitChild? row27928Orientation.signs box27928_6_gram26_run0 0 0 1 9 (92600923087172) false = box27928_6_gram26_left := by decide +kernel

private def box27928_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram26_run0 0 0 1 9 (92600923087172) true).map Grid.toRows)
private def box27928_6_gram26_right : Option (Grid 12) := box27928_6_gram26_rightRows.map Grid.ofRows
private theorem box27928_6_gram26_right_eq : splitChild? row27928Orientation.signs box27928_6_gram26_run0 0 0 1 9 (92600923087172) true = box27928_6_gram26_right := by decide +kernel

private def box27928_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram26_left.bind (run row27928Orientation.signs 32 0x4391829194a021907320409194a0a2968493a062439132914091926194a02190a2966092a0628691a091a08192612190a296a1968193b083a062a29180916091926190312190))).map Grid.toRows)
private def box27928_6_gram27_run0 : Option (Grid 12) := box27928_6_gram27_run0Rows.map Grid.ofRows
private theorem box27928_6_gram27_run0_eq : (box27928_6_gram26_left.bind (run row27928Orientation.signs 32 0x4391829194a021907320409194a0a2968493a062439132914091926194a02190a2966092a0628691a091a08192612190a296a1968193b083a062a29180916091926190312190)) = box27928_6_gram27_run0 := by decide +kernel

private def box27928_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram27_run0.bind (run row27928Orientation.signs 3 0x4391829194a0))).map Grid.toRows)
private def box27928_6_gram27_run32 : Option (Grid 12) := box27928_6_gram27_run32Rows.map Grid.ofRows
private theorem box27928_6_gram27_run32_eq : (box27928_6_gram27_run0.bind (run row27928Orientation.signs 3 0x4391829194a0)) = box27928_6_gram27_run32 := by decide +kernel

private theorem box27928_6_gram27_run : box27928_6_gram26_left.bind (run row27928Orientation.signs 35 0x4391829194a021907320409194a0a2968493a062439132914091926194a02190a2966092a0628691a091a08192612190a296a1968193b083a062a29180916091926190312190) = box27928_6_gram27_run32 :=
  run_from_eq row27928Orientation.signs 32 3 0x4391829194a021907320409194a0a2968493a062439132914091926194a02190a2966092a0628691a091a08192612190a296a1968193b083a062a29180916091926190312190 box27928_6_gram27_run0_eq (box27928_6_gram27_run32_eq)

private def box27928_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram27_run32 0 0 1 6 (72704643707437) false).map Grid.toRows)
private def box27928_6_gram27_left : Option (Grid 12) := box27928_6_gram27_leftRows.map Grid.ofRows
private theorem box27928_6_gram27_left_eq : splitChild? row27928Orientation.signs box27928_6_gram27_run32 0 0 1 6 (72704643707437) false = box27928_6_gram27_left := by decide +kernel

private def box27928_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_6_gram27_run32 0 0 1 6 (72704643707437) true).map Grid.toRows)
private def box27928_6_gram27_right : Option (Grid 12) := box27928_6_gram27_rightRows.map Grid.ofRows
private theorem box27928_6_gram27_right_eq : splitChild? row27928Orientation.signs box27928_6_gram27_run32 0 0 1 6 (72704643707437) true = box27928_6_gram27_right := by decide +kernel

private def box27928_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram27_left.bind (run row27928Orientation.signs 32 0x82748472874284914291948194a084b742b7b283a0628732b4902190b9407364b9837382b05194a03210a296b386b186b685a0627642649143918291429132914091856192618261506173416031852194a02190a2967182a0628691639143619261826152616031))).map Grid.toRows)
private def box27928_6_gram28_run0 : Option (Grid 12) := box27928_6_gram28_run0Rows.map Grid.ofRows
private theorem box27928_6_gram28_run0_eq : (box27928_6_gram27_left.bind (run row27928Orientation.signs 32 0x82748472874284914291948194a084b742b7b283a0628732b4902190b9407364b9837382b05194a03210a296b386b186b685a0627642649143918291429132914091856192618261506173416031852194a02190a2967182a0628691639143619261826152616031)) = box27928_6_gram28_run0 := by decide +kernel

private def box27928_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram28_run0.bind (run row27928Orientation.signs 20 0x82748472874284914291948194a084b742b7b283a0628732b4902190b9407364b9837382b05194a0))).map Grid.toRows)
private def box27928_6_gram28_run32 : Option (Grid 12) := box27928_6_gram28_run32Rows.map Grid.ofRows
private theorem box27928_6_gram28_run32_eq : (box27928_6_gram28_run0.bind (run row27928Orientation.signs 20 0x82748472874284914291948194a084b742b7b283a0628732b4902190b9407364b9837382b05194a0)) = box27928_6_gram28_run32 := by decide +kernel

private theorem box27928_6_gram28_run : box27928_6_gram27_left.bind (run row27928Orientation.signs 52 0x82748472874284914291948194a084b742b7b283a0628732b4902190b9407364b9837382b05194a03210a296b386b186b685a0627642649143918291429132914091856192618261506173416031852194a02190a2967182a0628691639143619261826152616031) = box27928_6_gram28_run32 :=
  run_from_eq row27928Orientation.signs 32 20 0x82748472874284914291948194a084b742b7b283a0628732b4902190b9407364b9837382b05194a03210a296b386b186b685a0627642649143918291429132914091856192618261506173416031852194a02190a2967182a0628691639143619261826152616031 box27928_6_gram28_run0_eq (box27928_6_gram28_run32_eq)

def box27928_6_gram28 : Tree 12 := .close 52 0x82748472874284914291948194a084b742b7b283a0628732b4902190b9407364b9837382b05194a03210a296b386b186b685a0627642649143918291429132914091856192618261506173416031852194a02190a2967182a0628691639143619261826152616031
private theorem box27928_6_gram28_checked : box27928_6_gram28.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box27928_6_gram28_run (by decide +kernel)

private def box27928_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram27_right.bind (run row27928Orientation.signs 32 0x328787b58764736482938472873276327532849164916391439182914291329185618261526186218521532194a0219091203210529621967364819373829162a06276428691639182914291409195619461436192615261326164316031))).map Grid.toRows)
private def box27928_6_gram29_run0 : Option (Grid 12) := box27928_6_gram29_run0Rows.map Grid.ofRows
private theorem box27928_6_gram29_run0_eq : (box27928_6_gram27_right.bind (run row27928Orientation.signs 32 0x328787b58764736482938472873276327532849164916391439182914291329185618261526186218521532194a0219091203210529621967364819373829162a06276428691639182914291409195619461436192615261326164316031)) = box27928_6_gram29_run0 := by decide +kernel

private def box27928_6_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram29_run0.bind (run row27928Orientation.signs 15 0x328787b58764736482938472873276327532849164916391439182914291))).map Grid.toRows)
private def box27928_6_gram29_run32 : Option (Grid 12) := box27928_6_gram29_run32Rows.map Grid.ofRows
private theorem box27928_6_gram29_run32_eq : (box27928_6_gram29_run0.bind (run row27928Orientation.signs 15 0x328787b58764736482938472873276327532849164916391439182914291)) = box27928_6_gram29_run32 := by decide +kernel

private theorem box27928_6_gram29_run : box27928_6_gram27_right.bind (run row27928Orientation.signs 47 0x328787b58764736482938472873276327532849164916391439182914291329185618261526186218521532194a0219091203210529621967364819373829162a06276428691639182914291409195619461436192615261326164316031) = box27928_6_gram29_run32 :=
  run_from_eq row27928Orientation.signs 32 15 0x328787b58764736482938472873276327532849164916391439182914291329185618261526186218521532194a0219091203210529621967364819373829162a06276428691639182914291409195619461436192615261326164316031 box27928_6_gram29_run0_eq (box27928_6_gram29_run32_eq)

def box27928_6_gram29 : Tree 12 := .close 47 0x328787b58764736482938472873276327532849164916391439182914291329185618261526186218521532194a0219091203210529621967364819373829162a06276428691639182914291409195619461436192615261326164316031
private theorem box27928_6_gram29_checked : box27928_6_gram29.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box27928_6_gram29_run (by decide +kernel)

def box27928_6_gram27 : Tree 12 := .split 35 0x4391829194a021907320409194a0a2968493a062439132914091926194a02190a2966092a0628691a091a08192612190a296a1968193b083a062a29180916091926190312190 1 6 (72704643707437) box27928_6_gram28 box27928_6_gram29
private theorem box27928_6_gram27_checked : box27928_6_gram27.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box27928_6_gram27_run box27928_6_gram27_left_eq box27928_6_gram27_right_eq box27928_6_gram28_checked box27928_6_gram29_checked

private def box27928_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_6_gram26_right.bind (run row27928Orientation.signs 8 0x91323291923132102193321021962190))).map Grid.toRows)
private def box27928_6_gram30_run0 : Option (Grid 12) := box27928_6_gram30_run0Rows.map Grid.ofRows
private theorem box27928_6_gram30_run0_eq : (box27928_6_gram26_right.bind (run row27928Orientation.signs 8 0x91323291923132102193321021962190)) = box27928_6_gram30_run0 := by decide +kernel

private theorem box27928_6_gram30_run : box27928_6_gram26_right.bind (run row27928Orientation.signs 8 0x91323291923132102193321021962190) = box27928_6_gram30_run0 :=
  box27928_6_gram30_run0_eq

def box27928_6_gram30 : Tree 12 := .close 8 0x91323291923132102193321021962190
private theorem box27928_6_gram30_checked : box27928_6_gram30.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box27928_6_gram30_run (by decide +kernel)

def box27928_6_gram26 : Tree 12 := .split 2 0xa1966031 1 9 (92600923087172) box27928_6_gram27 box27928_6_gram30
private theorem box27928_6_gram26_checked : box27928_6_gram26.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box27928_6_gram26_run box27928_6_gram26_left_eq box27928_6_gram26_right_eq box27928_6_gram27_checked box27928_6_gram30_checked

def box27928_6_gram18 : Tree 12 := .split 1 0x9031 1 6 (55157798500284) box27928_6_gram19 box27928_6_gram26
private theorem box27928_6_gram18_checked : box27928_6_gram18.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27928_6_gram18_run box27928_6_gram18_left_eq box27928_6_gram18_right_eq box27928_6_gram19_checked box27928_6_gram26_checked

def box27928_6_gram2 : Tree 12 := .split 0 0x0 1 9 (69907557819072) box27928_6_gram3 box27928_6_gram18
theorem box27928_6_gram2_checked : box27928_6_gram2.checkToFrom row27928Orientation.signs (fun _ => false) box27928_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27928_6_gram2_run box27928_6_gram2_left_eq box27928_6_gram2_right_eq box27928_6_gram3_checked box27928_6_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
