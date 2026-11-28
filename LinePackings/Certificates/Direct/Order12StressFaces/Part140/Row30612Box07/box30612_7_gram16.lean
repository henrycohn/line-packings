module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box07.Bounds

/-! # Gram checks for row 30612 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30612_7_gram16_run : box30612_7_gram0_right.bind (run row30612Orientation.signs 0 0x0) = box30612_7_gram0_right :=
  run_from_zero row30612Orientation.signs 0 box30612_7_gram0_right

private def box30612_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram0_right 0 0 8 9 (113890835932555) false).map Grid.toRows)
private def box30612_7_gram16_left : Option (Grid 12) := box30612_7_gram16_leftRows.map Grid.ofRows
private theorem box30612_7_gram16_left_eq : splitChild? row30612Orientation.signs box30612_7_gram0_right 0 0 8 9 (113890835932555) false = box30612_7_gram16_left := by decide +kernel

private def box30612_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram0_right 0 0 8 9 (113890835932555) true).map Grid.toRows)
private def box30612_7_gram16_right : Option (Grid 12) := box30612_7_gram16_rightRows.map Grid.ofRows
private theorem box30612_7_gram16_right_eq : splitChild? row30612Orientation.signs box30612_7_gram0_right 0 0 8 9 (113890835932555) true = box30612_7_gram16_right := by decide +kernel

private theorem box30612_7_gram17_run : box30612_7_gram16_left.bind (run row30612Orientation.signs 0 0x0) = box30612_7_gram16_left :=
  run_from_zero row30612Orientation.signs 0 box30612_7_gram16_left

private def box30612_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram16_left 0 0 8 10 (-72029283308754) false).map Grid.toRows)
private def box30612_7_gram17_left : Option (Grid 12) := box30612_7_gram17_leftRows.map Grid.ofRows
private theorem box30612_7_gram17_left_eq : splitChild? row30612Orientation.signs box30612_7_gram16_left 0 0 8 10 (-72029283308754) false = box30612_7_gram17_left := by decide +kernel

private def box30612_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram16_left 0 0 8 10 (-72029283308754) true).map Grid.toRows)
private def box30612_7_gram17_right : Option (Grid 12) := box30612_7_gram17_rightRows.map Grid.ofRows
private theorem box30612_7_gram17_right_eq : splitChild? row30612Orientation.signs box30612_7_gram16_left 0 0 8 10 (-72029283308754) true = box30612_7_gram17_right := by decide +kernel

private theorem box30612_7_gram18_run : box30612_7_gram17_left.bind (run row30612Orientation.signs 0 0x0) = box30612_7_gram17_left :=
  run_from_zero row30612Orientation.signs 0 box30612_7_gram17_left

private def box30612_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram17_left 0 0 8 9 (71334599095632) false).map Grid.toRows)
private def box30612_7_gram18_left : Option (Grid 12) := box30612_7_gram18_leftRows.map Grid.ofRows
private theorem box30612_7_gram18_left_eq : splitChild? row30612Orientation.signs box30612_7_gram17_left 0 0 8 9 (71334599095632) false = box30612_7_gram18_left := by decide +kernel

private def box30612_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram17_left 0 0 8 9 (71334599095632) true).map Grid.toRows)
private def box30612_7_gram18_right : Option (Grid 12) := box30612_7_gram18_rightRows.map Grid.ofRows
private theorem box30612_7_gram18_right_eq : splitChild? row30612Orientation.signs box30612_7_gram17_left 0 0 8 9 (71334599095632) true = box30612_7_gram18_right := by decide +kernel

private def box30612_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram18_left.bind (run row30612Orientation.signs 2 0xb983b398))).map Grid.toRows)
private def box30612_7_gram19_run0 : Option (Grid 12) := box30612_7_gram19_run0Rows.map Grid.ofRows
private theorem box30612_7_gram19_run0_eq : (box30612_7_gram18_left.bind (run row30612Orientation.signs 2 0xb983b398)) = box30612_7_gram19_run0 := by decide +kernel

private theorem box30612_7_gram19_run : box30612_7_gram18_left.bind (run row30612Orientation.signs 2 0xb983b398) = box30612_7_gram19_run0 :=
  box30612_7_gram19_run0_eq

def box30612_7_gram19 : Tree 12 := .close 2 0xb983b398
private theorem box30612_7_gram19_checked : box30612_7_gram19.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box30612_7_gram19_run (by decide +kernel)

private theorem box30612_7_gram20_run : box30612_7_gram18_right.bind (run row30612Orientation.signs 0 0x0) = box30612_7_gram18_right :=
  run_from_zero row30612Orientation.signs 0 box30612_7_gram18_right

private def box30612_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram18_right 0 0 8 10 (-93654743833776) false).map Grid.toRows)
private def box30612_7_gram20_left : Option (Grid 12) := box30612_7_gram20_leftRows.map Grid.ofRows
private theorem box30612_7_gram20_left_eq : splitChild? row30612Orientation.signs box30612_7_gram18_right 0 0 8 10 (-93654743833776) false = box30612_7_gram20_left := by decide +kernel

private def box30612_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram18_right 0 0 8 10 (-93654743833776) true).map Grid.toRows)
private def box30612_7_gram20_right : Option (Grid 12) := box30612_7_gram20_rightRows.map Grid.ofRows
private theorem box30612_7_gram20_right_eq : splitChild? row30612Orientation.signs box30612_7_gram18_right 0 0 8 10 (-93654743833776) true = box30612_7_gram20_right := by decide +kernel

private theorem box30612_7_gram21_run : box30612_7_gram20_left.bind (run row30612Orientation.signs 0 0x0) = box30612_7_gram20_left :=
  run_from_zero row30612Orientation.signs 0 box30612_7_gram20_left

private def box30612_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram20_left 0 0 8 9 (92612717514093) false).map Grid.toRows)
private def box30612_7_gram21_left : Option (Grid 12) := box30612_7_gram21_leftRows.map Grid.ofRows
private theorem box30612_7_gram21_left_eq : splitChild? row30612Orientation.signs box30612_7_gram20_left 0 0 8 9 (92612717514093) false = box30612_7_gram21_left := by decide +kernel

private def box30612_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram20_left 0 0 8 9 (92612717514093) true).map Grid.toRows)
private def box30612_7_gram21_right : Option (Grid 12) := box30612_7_gram21_rightRows.map Grid.ofRows
private theorem box30612_7_gram21_right_eq : splitChild? row30612Orientation.signs box30612_7_gram20_left 0 0 8 9 (92612717514093) true = box30612_7_gram21_right := by decide +kernel

private def box30612_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram21_left.bind (run row30612Orientation.signs 1 0xb398))).map Grid.toRows)
private def box30612_7_gram22_run0 : Option (Grid 12) := box30612_7_gram22_run0Rows.map Grid.ofRows
private theorem box30612_7_gram22_run0_eq : (box30612_7_gram21_left.bind (run row30612Orientation.signs 1 0xb398)) = box30612_7_gram22_run0 := by decide +kernel

private theorem box30612_7_gram22_run : box30612_7_gram21_left.bind (run row30612Orientation.signs 1 0xb398) = box30612_7_gram22_run0 :=
  box30612_7_gram22_run0_eq

private def box30612_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram22_run0 0 0 8 10 (-104467474096287) false).map Grid.toRows)
private def box30612_7_gram22_left : Option (Grid 12) := box30612_7_gram22_leftRows.map Grid.ofRows
private theorem box30612_7_gram22_left_eq : splitChild? row30612Orientation.signs box30612_7_gram22_run0 0 0 8 10 (-104467474096287) false = box30612_7_gram22_left := by decide +kernel

private def box30612_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram22_run0 0 0 8 10 (-104467474096287) true).map Grid.toRows)
private def box30612_7_gram22_right : Option (Grid 12) := box30612_7_gram22_rightRows.map Grid.ofRows
private theorem box30612_7_gram22_right_eq : splitChild? row30612Orientation.signs box30612_7_gram22_run0 0 0 8 10 (-104467474096287) true = box30612_7_gram22_right := by decide +kernel

private def box30612_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram22_left.bind (run row30612Orientation.signs 4 0x86a7764374a873a8))).map Grid.toRows)
private def box30612_7_gram23_run0 : Option (Grid 12) := box30612_7_gram23_run0Rows.map Grid.ofRows
private theorem box30612_7_gram23_run0_eq : (box30612_7_gram22_left.bind (run row30612Orientation.signs 4 0x86a7764374a873a8)) = box30612_7_gram23_run0 := by decide +kernel

private theorem box30612_7_gram23_run : box30612_7_gram22_left.bind (run row30612Orientation.signs 4 0x86a7764374a873a8) = box30612_7_gram23_run0 :=
  box30612_7_gram23_run0_eq

private def box30612_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram23_run0 0 0 8 9 (81973658304862) false).map Grid.toRows)
private def box30612_7_gram23_left : Option (Grid 12) := box30612_7_gram23_leftRows.map Grid.ofRows
private theorem box30612_7_gram23_left_eq : splitChild? row30612Orientation.signs box30612_7_gram23_run0 0 0 8 9 (81973658304862) false = box30612_7_gram23_left := by decide +kernel

private def box30612_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram23_run0 0 0 8 9 (81973658304862) true).map Grid.toRows)
private def box30612_7_gram23_right : Option (Grid 12) := box30612_7_gram23_rightRows.map Grid.ofRows
private theorem box30612_7_gram23_right_eq : splitChild? row30612Orientation.signs box30612_7_gram23_run0 0 0 8 9 (81973658304862) true = box30612_7_gram23_right := by decide +kernel

private def box30612_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram23_left.bind (run row30612Orientation.signs 13 0x70b2b083806181a4a1638063a38786b97398b68373b9b798b398))).map Grid.toRows)
private def box30612_7_gram24_run0 : Option (Grid 12) := box30612_7_gram24_run0Rows.map Grid.ofRows
private theorem box30612_7_gram24_run0_eq : (box30612_7_gram23_left.bind (run row30612Orientation.signs 13 0x70b2b083806181a4a1638063a38786b97398b68373b9b798b398)) = box30612_7_gram24_run0 := by decide +kernel

private theorem box30612_7_gram24_run : box30612_7_gram23_left.bind (run row30612Orientation.signs 13 0x70b2b083806181a4a1638063a38786b97398b68373b9b798b398) = box30612_7_gram24_run0 :=
  box30612_7_gram24_run0_eq

private def box30612_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram24_run0 0 0 8 10 (-109873839227543) false).map Grid.toRows)
private def box30612_7_gram24_left : Option (Grid 12) := box30612_7_gram24_leftRows.map Grid.ofRows
private theorem box30612_7_gram24_left_eq : splitChild? row30612Orientation.signs box30612_7_gram24_run0 0 0 8 10 (-109873839227543) false = box30612_7_gram24_left := by decide +kernel

private def box30612_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram24_run0 0 0 8 10 (-109873839227543) true).map Grid.toRows)
private def box30612_7_gram24_right : Option (Grid 12) := box30612_7_gram24_rightRows.map Grid.ofRows
private theorem box30612_7_gram24_right_eq : splitChild? row30612Orientation.signs box30612_7_gram24_run0 0 0 8 10 (-109873839227543) true = box30612_7_gram24_right := by decide +kernel

private def box30612_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram24_left.bind (run row30612Orientation.signs 19 0x7310739870983186908671a4a1849083a16381638063806186a997a874a873a886a7a38781a4))).map Grid.toRows)
private def box30612_7_gram25_run0 : Option (Grid 12) := box30612_7_gram25_run0Rows.map Grid.ofRows
private theorem box30612_7_gram25_run0_eq : (box30612_7_gram24_left.bind (run row30612Orientation.signs 19 0x7310739870983186908671a4a1849083a16381638063806186a997a874a873a886a7a38781a4)) = box30612_7_gram25_run0 := by decide +kernel

private theorem box30612_7_gram25_run : box30612_7_gram24_left.bind (run row30612Orientation.signs 19 0x7310739870983186908671a4a1849083a16381638063806186a997a874a873a886a7a38781a4) = box30612_7_gram25_run0 :=
  box30612_7_gram25_run0_eq

def box30612_7_gram25 : Tree 12 := .close 19 0x7310739870983186908671a4a1849083a16381638063806186a997a874a873a886a7a38781a4
private theorem box30612_7_gram25_checked : box30612_7_gram25.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box30612_7_gram25_run (by decide +kernel)

private def box30612_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram24_right.bind (run row30612Orientation.signs 13 0x82b982a9a2b8b298a2b7829792a6ba96a286b68386a9b7a897a8))).map Grid.toRows)
private def box30612_7_gram26_run0 : Option (Grid 12) := box30612_7_gram26_run0Rows.map Grid.ofRows
private theorem box30612_7_gram26_run0_eq : (box30612_7_gram24_right.bind (run row30612Orientation.signs 13 0x82b982a9a2b8b298a2b7829792a6ba96a286b68386a9b7a897a8)) = box30612_7_gram26_run0 := by decide +kernel

private theorem box30612_7_gram26_run : box30612_7_gram24_right.bind (run row30612Orientation.signs 13 0x82b982a9a2b8b298a2b7829792a6ba96a286b68386a9b7a897a8) = box30612_7_gram26_run0 :=
  box30612_7_gram26_run0_eq

def box30612_7_gram26 : Tree 12 := .close 13 0x82b982a9a2b8b298a2b7829792a6ba96a286b68386a9b7a897a8
private theorem box30612_7_gram26_checked : box30612_7_gram26.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box30612_7_gram26_run (by decide +kernel)

def box30612_7_gram24 : Tree 12 := .split 13 0x70b2b083806181a4a1638063a38786b97398b68373b9b798b398 8 10 (-109873839227543) box30612_7_gram25 box30612_7_gram26
private theorem box30612_7_gram24_checked : box30612_7_gram24.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box30612_7_gram24_run box30612_7_gram24_left_eq box30612_7_gram24_right_eq box30612_7_gram25_checked box30612_7_gram26_checked

private def box30612_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram23_right.bind (run row30612Orientation.signs 32 0x82b9829792a6a28782b992a6a28782b9829792a6a28770b282b992a6b265b08380618160b698a28781a4b683a1638063316086b963b986a78297a387b68376a2739886a7a287769473b982b994a8b798b398))).map Grid.toRows)
private def box30612_7_gram27_run0 : Option (Grid 12) := box30612_7_gram27_run0Rows.map Grid.ofRows
private theorem box30612_7_gram27_run0_eq : (box30612_7_gram23_right.bind (run row30612Orientation.signs 32 0x82b9829792a6a28782b992a6a28782b9829792a6a28770b282b992a6b265b08380618160b698a28781a4b683a1638063316086b963b986a78297a387b68376a2739886a7a287769473b982b994a8b798b398)) = box30612_7_gram27_run0 := by decide +kernel

private def box30612_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram27_run0.bind (run row30612Orientation.signs 9 0x82b9829792a6a28782b992a6a28782b98297))).map Grid.toRows)
private def box30612_7_gram27_run32 : Option (Grid 12) := box30612_7_gram27_run32Rows.map Grid.ofRows
private theorem box30612_7_gram27_run32_eq : (box30612_7_gram27_run0.bind (run row30612Orientation.signs 9 0x82b9829792a6a28782b992a6a28782b98297)) = box30612_7_gram27_run32 := by decide +kernel

private theorem box30612_7_gram27_run : box30612_7_gram23_right.bind (run row30612Orientation.signs 41 0x82b9829792a6a28782b992a6a28782b9829792a6a28770b282b992a6b265b08380618160b698a28781a4b683a1638063316086b963b986a78297a387b68376a2739886a7a287769473b982b994a8b798b398) = box30612_7_gram27_run32 :=
  run_from_eq row30612Orientation.signs 32 9 0x82b9829792a6a28782b992a6a28782b9829792a6a28770b282b992a6b265b08380618160b698a28781a4b683a1638063316086b963b986a78297a387b68376a2739886a7a287769473b982b994a8b798b398 box30612_7_gram27_run0_eq (box30612_7_gram27_run32_eq)

private def box30612_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram27_run32 0 0 8 10 (-109873839227543) false).map Grid.toRows)
private def box30612_7_gram27_left : Option (Grid 12) := box30612_7_gram27_leftRows.map Grid.ofRows
private theorem box30612_7_gram27_left_eq : splitChild? row30612Orientation.signs box30612_7_gram27_run32 0 0 8 10 (-109873839227543) false = box30612_7_gram27_left := by decide +kernel

private def box30612_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram27_run32 0 0 8 10 (-109873839227543) true).map Grid.toRows)
private def box30612_7_gram27_right : Option (Grid 12) := box30612_7_gram27_rightRows.map Grid.ofRows
private theorem box30612_7_gram27_right_eq : splitChild? row30612Orientation.signs box30612_7_gram27_run32 0 0 8 10 (-109873839227543) true = box30612_7_gram27_right := by decide +kernel

private def box30612_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram27_left.bind (run row30612Orientation.signs 32 0x80969083806360525071806171b050a995b885a7a087a596a0869086b17581a471a4b08390837083a163806395a2806195b874a886a785a7a387a287318681a4a184))).map Grid.toRows)
private def box30612_7_gram28_run0 : Option (Grid 12) := box30612_7_gram28_run0Rows.map Grid.ofRows
private theorem box30612_7_gram28_run0_eq : (box30612_7_gram27_left.bind (run row30612Orientation.signs 32 0x80969083806360525071806171b050a995b885a7a087a596a0869086b17581a471a4b08390837083a163806395a2806195b874a886a785a7a387a287318681a4a184)) = box30612_7_gram28_run0 := by decide +kernel

private def box30612_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram28_run0.bind (run row30612Orientation.signs 1 0x8096))).map Grid.toRows)
private def box30612_7_gram28_run32 : Option (Grid 12) := box30612_7_gram28_run32Rows.map Grid.ofRows
private theorem box30612_7_gram28_run32_eq : (box30612_7_gram28_run0.bind (run row30612Orientation.signs 1 0x8096)) = box30612_7_gram28_run32 := by decide +kernel

private theorem box30612_7_gram28_run : box30612_7_gram27_left.bind (run row30612Orientation.signs 33 0x80969083806360525071806171b050a995b885a7a087a596a0869086b17581a471a4b08390837083a163806395a2806195b874a886a785a7a387a287318681a4a184) = box30612_7_gram28_run32 :=
  run_from_eq row30612Orientation.signs 32 1 0x80969083806360525071806171b050a995b885a7a087a596a0869086b17581a471a4b08390837083a163806395a2806195b874a886a785a7a387a287318681a4a184 box30612_7_gram28_run0_eq (box30612_7_gram28_run32_eq)

def box30612_7_gram28 : Tree 12 := .close 33 0x80969083806360525071806171b050a995b885a7a087a596a0869086b17581a471a4b08390837083a163806395a2806195b874a886a785a7a387a287318681a4a184
private theorem box30612_7_gram28_checked : box30612_7_gram28.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box30612_7_gram28_run (by decide +kernel)

private def box30612_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram27_right.bind (run row30612Orientation.signs 32 0x321032b931b821a8b29882a7a18792a6b17581a471a4a284a184a16361524251543171b021b08160316053ba54b885a78297a287a5963186b17581a471a4b09380939083a163214370b295a290426042b071806171b03240423082b932b995b843b8b4a892a6b420a28742873186b17581a471a4a184b09390837083a1638061816082b9829792a631869086b26581a4a16380638061b7a894a874a8b69886a785a7a387a287))).map Grid.toRows)
private def box30612_7_gram29_run0 : Option (Grid 12) := box30612_7_gram29_run0Rows.map Grid.ofRows
private theorem box30612_7_gram29_run0_eq : (box30612_7_gram27_right.bind (run row30612Orientation.signs 32 0x321032b931b821a8b29882a7a18792a6b17581a471a4a284a184a16361524251543171b021b08160316053ba54b885a78297a287a5963186b17581a471a4b09380939083a163214370b295a290426042b071806171b03240423082b932b995b843b8b4a892a6b420a28742873186b17581a471a4a184b09390837083a1638061816082b9829792a631869086b26581a4a16380638061b7a894a874a8b69886a785a7a387a287)) = box30612_7_gram29_run0 := by decide +kernel

private def box30612_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram29_run0.bind (run row30612Orientation.signs 32 0x321032b931b821a8b29882a7a18792a6b17581a471a4a284a184a16361524251543171b021b08160316053ba54b885a78297a287a5963186b17581a471a4b09380939083a163214370b295a290426042b071806171b03240423082b932b995b843b8b4a892a6))).map Grid.toRows)
private def box30612_7_gram29_run32 : Option (Grid 12) := box30612_7_gram29_run32Rows.map Grid.ofRows
private theorem box30612_7_gram29_run32_eq : (box30612_7_gram29_run0.bind (run row30612Orientation.signs 32 0x321032b931b821a8b29882a7a18792a6b17581a471a4a284a184a16361524251543171b021b08160316053ba54b885a78297a287a5963186b17581a471a4b09380939083a163214370b295a290426042b071806171b03240423082b932b995b843b8b4a892a6)) = box30612_7_gram29_run32 := by decide +kernel

private def box30612_7_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram29_run32.bind (run row30612Orientation.signs 19 0x321032b931b821a8b29882a7a18792a6b17581a471a4a284a184a16361524251543171b021b0))).map Grid.toRows)
private def box30612_7_gram29_run64 : Option (Grid 12) := box30612_7_gram29_run64Rows.map Grid.ofRows
private theorem box30612_7_gram29_run64_eq : (box30612_7_gram29_run32.bind (run row30612Orientation.signs 19 0x321032b931b821a8b29882a7a18792a6b17581a471a4a284a184a16361524251543171b021b0)) = box30612_7_gram29_run64 := by decide +kernel

private theorem box30612_7_gram29_run : box30612_7_gram27_right.bind (run row30612Orientation.signs 83 0x321032b931b821a8b29882a7a18792a6b17581a471a4a284a184a16361524251543171b021b08160316053ba54b885a78297a287a5963186b17581a471a4b09380939083a163214370b295a290426042b071806171b03240423082b932b995b843b8b4a892a6b420a28742873186b17581a471a4a184b09390837083a1638061816082b9829792a631869086b26581a4a16380638061b7a894a874a8b69886a785a7a387a287) = box30612_7_gram29_run64 :=
  run_from_eq row30612Orientation.signs 32 51 0x321032b931b821a8b29882a7a18792a6b17581a471a4a284a184a16361524251543171b021b08160316053ba54b885a78297a287a5963186b17581a471a4b09380939083a163214370b295a290426042b071806171b03240423082b932b995b843b8b4a892a6b420a28742873186b17581a471a4a184b09390837083a1638061816082b9829792a631869086b26581a4a16380638061b7a894a874a8b69886a785a7a387a287 box30612_7_gram29_run0_eq (run_from_eq row30612Orientation.signs 32 19 0x321032b931b821a8b29882a7a18792a6b17581a471a4a284a184a16361524251543171b021b08160316053ba54b885a78297a287a5963186b17581a471a4b09380939083a163214370b295a290426042b071806171b03240423082b932b995b843b8b4a892a6 box30612_7_gram29_run32_eq (box30612_7_gram29_run64_eq))

def box30612_7_gram29 : Tree 12 := .close 83 0x321032b931b821a8b29882a7a18792a6b17581a471a4a284a184a16361524251543171b021b08160316053ba54b885a78297a287a5963186b17581a471a4b09380939083a163214370b295a290426042b071806171b03240423082b932b995b843b8b4a892a6b420a28742873186b17581a471a4a184b09390837083a1638061816082b9829792a631869086b26581a4a16380638061b7a894a874a8b69886a785a7a387a287
private theorem box30612_7_gram29_checked : box30612_7_gram29.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box30612_7_gram29_run (by decide +kernel)

def box30612_7_gram27 : Tree 12 := .split 41 0x82b9829792a6a28782b992a6a28782b9829792a6a28770b282b992a6b265b08380618160b698a28781a4b683a1638063316086b963b986a78297a387b68376a2739886a7a287769473b982b994a8b798b398 8 10 (-109873839227543) box30612_7_gram28 box30612_7_gram29
private theorem box30612_7_gram27_checked : box30612_7_gram27.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box30612_7_gram27_run box30612_7_gram27_left_eq box30612_7_gram27_right_eq box30612_7_gram28_checked box30612_7_gram29_checked

def box30612_7_gram23 : Tree 12 := .split 4 0x86a7764374a873a8 8 9 (81973658304862) box30612_7_gram24 box30612_7_gram27
private theorem box30612_7_gram23_checked : box30612_7_gram23.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box30612_7_gram23_run box30612_7_gram23_left_eq box30612_7_gram23_right_eq box30612_7_gram24_checked box30612_7_gram27_checked

private def box30612_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram22_right.bind (run row30612Orientation.signs 6 0xa287829782a7a2b773b9b7a8))).map Grid.toRows)
private def box30612_7_gram30_run0 : Option (Grid 12) := box30612_7_gram30_run0Rows.map Grid.ofRows
private theorem box30612_7_gram30_run0_eq : (box30612_7_gram22_right.bind (run row30612Orientation.signs 6 0xa287829782a7a2b773b9b7a8)) = box30612_7_gram30_run0 := by decide +kernel

private theorem box30612_7_gram30_run : box30612_7_gram22_right.bind (run row30612Orientation.signs 6 0xa287829782a7a2b773b9b7a8) = box30612_7_gram30_run0 :=
  box30612_7_gram30_run0_eq

private def box30612_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram30_run0 0 0 8 9 (81973658304862) false).map Grid.toRows)
private def box30612_7_gram30_left : Option (Grid 12) := box30612_7_gram30_leftRows.map Grid.ofRows
private theorem box30612_7_gram30_left_eq : splitChild? row30612Orientation.signs box30612_7_gram30_run0 0 0 8 9 (81973658304862) false = box30612_7_gram30_left := by decide +kernel

private def box30612_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram30_run0 0 0 8 9 (81973658304862) true).map Grid.toRows)
private def box30612_7_gram30_right : Option (Grid 12) := box30612_7_gram30_rightRows.map Grid.ofRows
private theorem box30612_7_gram30_right_eq : splitChild? row30612Orientation.signs box30612_7_gram30_run0 0 0 8 9 (81973658304862) true = box30612_7_gram30_right := by decide +kernel

private def box30612_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram30_left.bind (run row30612Orientation.signs 6 0xa2b8b2a8ba98a298829792a6))).map Grid.toRows)
private def box30612_7_gram31_run0 : Option (Grid 12) := box30612_7_gram31_run0Rows.map Grid.ofRows
private theorem box30612_7_gram31_run0_eq : (box30612_7_gram30_left.bind (run row30612Orientation.signs 6 0xa2b8b2a8ba98a298829792a6)) = box30612_7_gram31_run0 := by decide +kernel

private theorem box30612_7_gram31_run : box30612_7_gram30_left.bind (run row30612Orientation.signs 6 0xa2b8b2a8ba98a298829792a6) = box30612_7_gram31_run0 :=
  box30612_7_gram31_run0_eq

def box30612_7_gram31 : Tree 12 := .close 6 0xa2b8b2a8ba98a298829792a6
private theorem box30612_7_gram31_checked : box30612_7_gram31.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box30612_7_gram31_run (by decide +kernel)

private def box30612_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram30_right.bind (run row30612Orientation.signs 21 0x82b976a2b298a28782b992a686b963b9a287b68382b9b29886a7829792a676a2a28782b9b398739892a6))).map Grid.toRows)
private def box30612_7_gram32_run0 : Option (Grid 12) := box30612_7_gram32_run0Rows.map Grid.ofRows
private theorem box30612_7_gram32_run0_eq : (box30612_7_gram30_right.bind (run row30612Orientation.signs 21 0x82b976a2b298a28782b992a686b963b9a287b68382b9b29886a7829792a676a2a28782b9b398739892a6)) = box30612_7_gram32_run0 := by decide +kernel

private theorem box30612_7_gram32_run : box30612_7_gram30_right.bind (run row30612Orientation.signs 21 0x82b976a2b298a28782b992a686b963b9a287b68382b9b29886a7829792a676a2a28782b9b398739892a6) = box30612_7_gram32_run0 :=
  box30612_7_gram32_run0_eq

private def box30612_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram32_run0 0 0 8 10 (-99061108965032) false).map Grid.toRows)
private def box30612_7_gram32_left : Option (Grid 12) := box30612_7_gram32_leftRows.map Grid.ofRows
private theorem box30612_7_gram32_left_eq : splitChild? row30612Orientation.signs box30612_7_gram32_run0 0 0 8 10 (-99061108965032) false = box30612_7_gram32_left := by decide +kernel

private def box30612_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram32_run0 0 0 8 10 (-99061108965032) true).map Grid.toRows)
private def box30612_7_gram32_right : Option (Grid 12) := box30612_7_gram32_rightRows.map Grid.ofRows
private theorem box30612_7_gram32_right_eq : splitChild? row30612Orientation.signs box30612_7_gram32_run0 0 0 8 10 (-99061108965032) true = box30612_7_gram32_right := by decide +kernel

private def box30612_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram32_left.bind (run row30612Orientation.signs 22 0x321032b921a8a29882a7a28792a6a286a186318681a4a184a163816382b986a9b29886a78297a387a28792a6))).map Grid.toRows)
private def box30612_7_gram33_run0 : Option (Grid 12) := box30612_7_gram33_run0Rows.map Grid.ofRows
private theorem box30612_7_gram33_run0_eq : (box30612_7_gram32_left.bind (run row30612Orientation.signs 22 0x321032b921a8a29882a7a28792a6a286a186318681a4a184a163816382b986a9b29886a78297a387a28792a6)) = box30612_7_gram33_run0 := by decide +kernel

private theorem box30612_7_gram33_run : box30612_7_gram32_left.bind (run row30612Orientation.signs 22 0x321032b921a8a29882a7a28792a6a286a186318681a4a184a163816382b986a9b29886a78297a387a28792a6) = box30612_7_gram33_run0 :=
  box30612_7_gram33_run0_eq

def box30612_7_gram33 : Tree 12 := .close 22 0x321032b921a8a29882a7a28792a6a286a186318681a4a184a163816382b986a9b29886a78297a387a28792a6
private theorem box30612_7_gram33_checked : box30612_7_gram33.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box30612_7_gram33_run (by decide +kernel)

private def box30612_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram32_right.bind (run row30612Orientation.signs 3 0xa5b8ba9885a7))).map Grid.toRows)
private def box30612_7_gram34_run0 : Option (Grid 12) := box30612_7_gram34_run0Rows.map Grid.ofRows
private theorem box30612_7_gram34_run0_eq : (box30612_7_gram32_right.bind (run row30612Orientation.signs 3 0xa5b8ba9885a7)) = box30612_7_gram34_run0 := by decide +kernel

private theorem box30612_7_gram34_run : box30612_7_gram32_right.bind (run row30612Orientation.signs 3 0xa5b8ba9885a7) = box30612_7_gram34_run0 :=
  box30612_7_gram34_run0_eq

def box30612_7_gram34 : Tree 12 := .close 3 0xa5b8ba9885a7
private theorem box30612_7_gram34_checked : box30612_7_gram34.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box30612_7_gram34_run (by decide +kernel)

def box30612_7_gram32 : Tree 12 := .split 21 0x82b976a2b298a28782b992a686b963b9a287b68382b9b29886a7829792a676a2a28782b9b398739892a6 8 10 (-99061108965032) box30612_7_gram33 box30612_7_gram34
private theorem box30612_7_gram32_checked : box30612_7_gram32.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box30612_7_gram32_run box30612_7_gram32_left_eq box30612_7_gram32_right_eq box30612_7_gram33_checked box30612_7_gram34_checked

def box30612_7_gram30 : Tree 12 := .split 6 0xa287829782a7a2b773b9b7a8 8 9 (81973658304862) box30612_7_gram31 box30612_7_gram32
private theorem box30612_7_gram30_checked : box30612_7_gram30.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box30612_7_gram30_run box30612_7_gram30_left_eq box30612_7_gram30_right_eq box30612_7_gram31_checked box30612_7_gram32_checked

def box30612_7_gram22 : Tree 12 := .split 1 0xb398 8 10 (-104467474096287) box30612_7_gram23 box30612_7_gram30
private theorem box30612_7_gram22_checked : box30612_7_gram22.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box30612_7_gram22_run box30612_7_gram22_left_eq box30612_7_gram22_right_eq box30612_7_gram23_checked box30612_7_gram30_checked

private def box30612_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram21_right.bind (run row30612Orientation.signs 4 0x76a2a28782b9b398))).map Grid.toRows)
private def box30612_7_gram35_run0 : Option (Grid 12) := box30612_7_gram35_run0Rows.map Grid.ofRows
private theorem box30612_7_gram35_run0_eq : (box30612_7_gram21_right.bind (run row30612Orientation.signs 4 0x76a2a28782b9b398)) = box30612_7_gram35_run0 := by decide +kernel

private theorem box30612_7_gram35_run : box30612_7_gram21_right.bind (run row30612Orientation.signs 4 0x76a2a28782b9b398) = box30612_7_gram35_run0 :=
  box30612_7_gram35_run0_eq

private def box30612_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram35_run0 0 0 8 10 (-104467474096287) false).map Grid.toRows)
private def box30612_7_gram35_left : Option (Grid 12) := box30612_7_gram35_leftRows.map Grid.ofRows
private theorem box30612_7_gram35_left_eq : splitChild? row30612Orientation.signs box30612_7_gram35_run0 0 0 8 10 (-104467474096287) false = box30612_7_gram35_left := by decide +kernel

private def box30612_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram35_run0 0 0 8 10 (-104467474096287) true).map Grid.toRows)
private def box30612_7_gram35_right : Option (Grid 12) := box30612_7_gram35_rightRows.map Grid.ofRows
private theorem box30612_7_gram35_right_eq : splitChild? row30612Orientation.signs box30612_7_gram35_run0 0 0 8 10 (-104467474096287) true = box30612_7_gram35_right := by decide +kernel

private def box30612_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram35_left.bind (run row30612Orientation.signs 32 0x32414231219032409130213032b943b831b8b4a821a882a7429792a6a295b175917581a471a4b1a39083a16395a280618631b42095b831b885a7a287a596b17581a471a4a184b0939083a16391638163904280613160423086b985b963b982b932b995b885a7429792a6a596b695b18581a4a16395a295b8b7a894a874a8a39886a785a7a287))).map Grid.toRows)
private def box30612_7_gram36_run0 : Option (Grid 12) := box30612_7_gram36_run0Rows.map Grid.ofRows
private theorem box30612_7_gram36_run0_eq : (box30612_7_gram35_left.bind (run row30612Orientation.signs 32 0x32414231219032409130213032b943b831b8b4a821a882a7429792a6a295b175917581a471a4b1a39083a16395a280618631b42095b831b885a7a287a596b17581a471a4a184b0939083a16391638163904280613160423086b985b963b982b932b995b885a7429792a6a596b695b18581a4a16395a295b8b7a894a874a8a39886a785a7a287)) = box30612_7_gram36_run0 := by decide +kernel

private def box30612_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram36_run0.bind (run row30612Orientation.signs 32 0x32414231219032409130213032b943b831b8b4a821a882a7429792a6a295b175917581a471a4b1a39083a16395a280618631b42095b831b885a7a287a596b17581a471a4a184))).map Grid.toRows)
private def box30612_7_gram36_run32 : Option (Grid 12) := box30612_7_gram36_run32Rows.map Grid.ofRows
private theorem box30612_7_gram36_run32_eq : (box30612_7_gram36_run0.bind (run row30612Orientation.signs 32 0x32414231219032409130213032b943b831b8b4a821a882a7429792a6a295b175917581a471a4b1a39083a16395a280618631b42095b831b885a7a287a596b17581a471a4a184)) = box30612_7_gram36_run32 := by decide +kernel

private def box30612_7_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram36_run32.bind (run row30612Orientation.signs 3 0x324142312190))).map Grid.toRows)
private def box30612_7_gram36_run64 : Option (Grid 12) := box30612_7_gram36_run64Rows.map Grid.ofRows
private theorem box30612_7_gram36_run64_eq : (box30612_7_gram36_run32.bind (run row30612Orientation.signs 3 0x324142312190)) = box30612_7_gram36_run64 := by decide +kernel

private theorem box30612_7_gram36_run : box30612_7_gram35_left.bind (run row30612Orientation.signs 67 0x32414231219032409130213032b943b831b8b4a821a882a7429792a6a295b175917581a471a4b1a39083a16395a280618631b42095b831b885a7a287a596b17581a471a4a184b0939083a16391638163904280613160423086b985b963b982b932b995b885a7429792a6a596b695b18581a4a16395a295b8b7a894a874a8a39886a785a7a287) = box30612_7_gram36_run64 :=
  run_from_eq row30612Orientation.signs 32 35 0x32414231219032409130213032b943b831b8b4a821a882a7429792a6a295b175917581a471a4b1a39083a16395a280618631b42095b831b885a7a287a596b17581a471a4a184b0939083a16391638163904280613160423086b985b963b982b932b995b885a7429792a6a596b695b18581a4a16395a295b8b7a894a874a8a39886a785a7a287 box30612_7_gram36_run0_eq (run_from_eq row30612Orientation.signs 32 3 0x32414231219032409130213032b943b831b8b4a821a882a7429792a6a295b175917581a471a4b1a39083a16395a280618631b42095b831b885a7a287a596b17581a471a4a184 box30612_7_gram36_run32_eq (box30612_7_gram36_run64_eq))

def box30612_7_gram36 : Tree 12 := .close 67 0x32414231219032409130213032b943b831b8b4a821a882a7429792a6a295b175917581a471a4b1a39083a16395a280618631b42095b831b885a7a287a596b17581a471a4a184b0939083a16391638163904280613160423086b985b963b982b932b995b885a7429792a6a596b695b18581a4a16395a295b8b7a894a874a8a39886a785a7a287
private theorem box30612_7_gram36_checked : box30612_7_gram36.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box30612_7_gram36_run (by decide +kernel)

private def box30612_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram35_right.bind (run row30612Orientation.signs 17 0x86b963b9b683806363b9b68386b963b9b68363b9b68363b9b683b7a874a886a785a7))).map Grid.toRows)
private def box30612_7_gram37_run0 : Option (Grid 12) := box30612_7_gram37_run0Rows.map Grid.ofRows
private theorem box30612_7_gram37_run0_eq : (box30612_7_gram35_right.bind (run row30612Orientation.signs 17 0x86b963b9b683806363b9b68386b963b9b68363b9b68363b9b683b7a874a886a785a7)) = box30612_7_gram37_run0 := by decide +kernel

private theorem box30612_7_gram37_run : box30612_7_gram35_right.bind (run row30612Orientation.signs 17 0x86b963b9b683806363b9b68386b963b9b68363b9b68363b9b683b7a874a886a785a7) = box30612_7_gram37_run0 :=
  box30612_7_gram37_run0_eq

private def box30612_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram37_run0 0 0 8 9 (103251776723324) false).map Grid.toRows)
private def box30612_7_gram37_left : Option (Grid 12) := box30612_7_gram37_leftRows.map Grid.ofRows
private theorem box30612_7_gram37_left_eq : splitChild? row30612Orientation.signs box30612_7_gram37_run0 0 0 8 9 (103251776723324) false = box30612_7_gram37_left := by decide +kernel

private def box30612_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram37_run0 0 0 8 9 (103251776723324) true).map Grid.toRows)
private def box30612_7_gram37_right : Option (Grid 12) := box30612_7_gram37_rightRows.map Grid.ofRows
private theorem box30612_7_gram37_right_eq : splitChild? row30612Orientation.signs box30612_7_gram37_run0 0 0 8 9 (103251776723324) true = box30612_7_gram37_right := by decide +kernel

private def box30612_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram37_left.bind (run row30612Orientation.signs 32 0x31a661b5a184b19381939183316031b8b175917581a471a4b1a3a16391636052507171b095b831b850b7b17581a471a47094a184b1a3b0839083a16370b2b0428061816085b931b8b698a3879086b17581a471a4a184b1a3b083a163806395a280618160316086b963b995b873984297a28781a4a184b683a16381638063316073b963b982b994a8b798b498b398a398))).map Grid.toRows)
private def box30612_7_gram38_run0 : Option (Grid 12) := box30612_7_gram38_run0Rows.map Grid.ofRows
private theorem box30612_7_gram38_run0_eq : (box30612_7_gram37_left.bind (run row30612Orientation.signs 32 0x31a661b5a184b19381939183316031b8b175917581a471a4b1a3a16391636052507171b095b831b850b7b17581a471a47094a184b1a3b0839083a16370b2b0428061816085b931b8b698a3879086b17581a471a4a184b1a3b083a163806395a280618160316086b963b995b873984297a28781a4a184b683a16381638063316073b963b982b994a8b798b498b398a398)) = box30612_7_gram38_run0 := by decide +kernel

private def box30612_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram38_run0.bind (run row30612Orientation.signs 32 0x31a661b5a184b19381939183316031b8b175917581a471a4b1a3a16391636052507171b095b831b850b7b17581a471a47094a184b1a3b0839083a16370b2b0428061816085b931b8b698a3879086b175))).map Grid.toRows)
private def box30612_7_gram38_run32 : Option (Grid 12) := box30612_7_gram38_run32Rows.map Grid.ofRows
private theorem box30612_7_gram38_run32_eq : (box30612_7_gram38_run0.bind (run row30612Orientation.signs 32 0x31a661b5a184b19381939183316031b8b175917581a471a4b1a3a16391636052507171b095b831b850b7b17581a471a47094a184b1a3b0839083a16370b2b0428061816085b931b8b698a3879086b175)) = box30612_7_gram38_run32 := by decide +kernel

private def box30612_7_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram38_run32.bind (run row30612Orientation.signs 8 0x31a661b5a184b19381939183316031b8))).map Grid.toRows)
private def box30612_7_gram38_run64 : Option (Grid 12) := box30612_7_gram38_run64Rows.map Grid.ofRows
private theorem box30612_7_gram38_run64_eq : (box30612_7_gram38_run32.bind (run row30612Orientation.signs 8 0x31a661b5a184b19381939183316031b8)) = box30612_7_gram38_run64 := by decide +kernel

private theorem box30612_7_gram38_run : box30612_7_gram37_left.bind (run row30612Orientation.signs 72 0x31a661b5a184b19381939183316031b8b175917581a471a4b1a3a16391636052507171b095b831b850b7b17581a471a47094a184b1a3b0839083a16370b2b0428061816085b931b8b698a3879086b17581a471a4a184b1a3b083a163806395a280618160316086b963b995b873984297a28781a4a184b683a16381638063316073b963b982b994a8b798b498b398a398) = box30612_7_gram38_run64 :=
  run_from_eq row30612Orientation.signs 32 40 0x31a661b5a184b19381939183316031b8b175917581a471a4b1a3a16391636052507171b095b831b850b7b17581a471a47094a184b1a3b0839083a16370b2b0428061816085b931b8b698a3879086b17581a471a4a184b1a3b083a163806395a280618160316086b963b995b873984297a28781a4a184b683a16381638063316073b963b982b994a8b798b498b398a398 box30612_7_gram38_run0_eq (run_from_eq row30612Orientation.signs 32 8 0x31a661b5a184b19381939183316031b8b175917581a471a4b1a3a16391636052507171b095b831b850b7b17581a471a47094a184b1a3b0839083a16370b2b0428061816085b931b8b698a3879086b175 box30612_7_gram38_run32_eq (box30612_7_gram38_run64_eq))

def box30612_7_gram38 : Tree 12 := .close 72 0x31a661b5a184b19381939183316031b8b175917581a471a4b1a3a16391636052507171b095b831b850b7b17581a471a47094a184b1a3b0839083a16370b2b0428061816085b931b8b698a3879086b17581a471a4a184b1a3b083a163806395a280618160316086b963b995b873984297a28781a4a184b683a16381638063316073b963b982b994a8b798b498b398a398
private theorem box30612_7_gram38_checked : box30612_7_gram38.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box30612_7_gram38_run (by decide +kernel)

private def box30612_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram37_right.bind (run row30612Orientation.signs 20 0x321021ba31b8a287b17581a471a4a184b1a3a1638163316063b982b932b9b398a398a184b6838160))).map Grid.toRows)
private def box30612_7_gram39_run0 : Option (Grid 12) := box30612_7_gram39_run0Rows.map Grid.ofRows
private theorem box30612_7_gram39_run0_eq : (box30612_7_gram37_right.bind (run row30612Orientation.signs 20 0x321021ba31b8a287b17581a471a4a184b1a3a1638163316063b982b932b9b398a398a184b6838160)) = box30612_7_gram39_run0 := by decide +kernel

private theorem box30612_7_gram39_run : box30612_7_gram37_right.bind (run row30612Orientation.signs 20 0x321021ba31b8a287b17581a471a4a184b1a3a1638163316063b982b932b9b398a398a184b6838160) = box30612_7_gram39_run0 :=
  box30612_7_gram39_run0_eq

def box30612_7_gram39 : Tree 12 := .close 20 0x321021ba31b8a287b17581a471a4a184b1a3a1638163316063b982b932b9b398a398a184b6838160
private theorem box30612_7_gram39_checked : box30612_7_gram39.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box30612_7_gram39_run (by decide +kernel)

def box30612_7_gram37 : Tree 12 := .split 17 0x86b963b9b683806363b9b68386b963b9b68363b9b68363b9b683b7a874a886a785a7 8 9 (103251776723324) box30612_7_gram38 box30612_7_gram39
private theorem box30612_7_gram37_checked : box30612_7_gram37.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box30612_7_gram37_run box30612_7_gram37_left_eq box30612_7_gram37_right_eq box30612_7_gram38_checked box30612_7_gram39_checked

def box30612_7_gram35 : Tree 12 := .split 4 0x76a2a28782b9b398 8 10 (-104467474096287) box30612_7_gram36 box30612_7_gram37
private theorem box30612_7_gram35_checked : box30612_7_gram35.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box30612_7_gram35_run box30612_7_gram35_left_eq box30612_7_gram35_right_eq box30612_7_gram36_checked box30612_7_gram37_checked

def box30612_7_gram21 : Tree 12 := .split 0 0x0 8 9 (92612717514093) box30612_7_gram22 box30612_7_gram35
private theorem box30612_7_gram21_checked : box30612_7_gram21.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box30612_7_gram21_run box30612_7_gram21_left_eq box30612_7_gram21_right_eq box30612_7_gram22_checked box30612_7_gram35_checked

private def box30612_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram20_right.bind (run row30612Orientation.signs 1 0x82a7))).map Grid.toRows)
private def box30612_7_gram40_run0 : Option (Grid 12) := box30612_7_gram40_run0Rows.map Grid.ofRows
private theorem box30612_7_gram40_run0_eq : (box30612_7_gram20_right.bind (run row30612Orientation.signs 1 0x82a7)) = box30612_7_gram40_run0 := by decide +kernel

private theorem box30612_7_gram40_run : box30612_7_gram20_right.bind (run row30612Orientation.signs 1 0x82a7) = box30612_7_gram40_run0 :=
  box30612_7_gram40_run0_eq

private def box30612_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram40_run0 0 0 8 9 (92612717514093) false).map Grid.toRows)
private def box30612_7_gram40_left : Option (Grid 12) := box30612_7_gram40_leftRows.map Grid.ofRows
private theorem box30612_7_gram40_left_eq : splitChild? row30612Orientation.signs box30612_7_gram40_run0 0 0 8 9 (92612717514093) false = box30612_7_gram40_left := by decide +kernel

private def box30612_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram40_run0 0 0 8 9 (92612717514093) true).map Grid.toRows)
private def box30612_7_gram40_right : Option (Grid 12) := box30612_7_gram40_rightRows.map Grid.ofRows
private theorem box30612_7_gram40_right_eq : splitChild? row30612Orientation.signs box30612_7_gram40_run0 0 0 8 9 (92612717514093) true = box30612_7_gram40_right := by decide +kernel

private def box30612_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram40_left.bind (run row30612Orientation.signs 16 0xb596958685ba86b986a985a7b6a286a2a29882baa298829792a6a28786a78297))).map Grid.toRows)
private def box30612_7_gram41_run0 : Option (Grid 12) := box30612_7_gram41_run0Rows.map Grid.ofRows
private theorem box30612_7_gram41_run0_eq : (box30612_7_gram40_left.bind (run row30612Orientation.signs 16 0xb596958685ba86b986a985a7b6a286a2a29882baa298829792a6a28786a78297)) = box30612_7_gram41_run0 := by decide +kernel

private theorem box30612_7_gram41_run : box30612_7_gram40_left.bind (run row30612Orientation.signs 16 0xb596958685ba86b986a985a7b6a286a2a29882baa298829792a6a28786a78297) = box30612_7_gram41_run0 :=
  box30612_7_gram41_run0_eq

def box30612_7_gram41 : Tree 12 := .close 16 0xb596958685ba86b986a985a7b6a286a2a29882baa298829792a6a28786a78297
private theorem box30612_7_gram41_checked : box30612_7_gram41.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box30612_7_gram41_run (by decide +kernel)

private theorem box30612_7_gram42_run : box30612_7_gram40_right.bind (run row30612Orientation.signs 0 0x0) = box30612_7_gram40_right :=
  run_from_zero row30612Orientation.signs 0 box30612_7_gram40_right

private def box30612_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram40_right 0 0 8 10 (-82842013571265) false).map Grid.toRows)
private def box30612_7_gram42_left : Option (Grid 12) := box30612_7_gram42_leftRows.map Grid.ofRows
private theorem box30612_7_gram42_left_eq : splitChild? row30612Orientation.signs box30612_7_gram40_right 0 0 8 10 (-82842013571265) false = box30612_7_gram42_left := by decide +kernel

private def box30612_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram40_right 0 0 8 10 (-82842013571265) true).map Grid.toRows)
private def box30612_7_gram42_right : Option (Grid 12) := box30612_7_gram42_rightRows.map Grid.ofRows
private theorem box30612_7_gram42_right_eq : splitChild? row30612Orientation.signs box30612_7_gram40_right 0 0 8 10 (-82842013571265) true = box30612_7_gram42_right := by decide +kernel

private def box30612_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram42_left.bind (run row30612Orientation.signs 8 0xb69595b8b4a785bab7a874a873a885a7))).map Grid.toRows)
private def box30612_7_gram43_run0 : Option (Grid 12) := box30612_7_gram43_run0Rows.map Grid.ofRows
private theorem box30612_7_gram43_run0_eq : (box30612_7_gram42_left.bind (run row30612Orientation.signs 8 0xb69595b8b4a785bab7a874a873a885a7)) = box30612_7_gram43_run0 := by decide +kernel

private theorem box30612_7_gram43_run : box30612_7_gram42_left.bind (run row30612Orientation.signs 8 0xb69595b8b4a785bab7a874a873a885a7) = box30612_7_gram43_run0 :=
  box30612_7_gram43_run0_eq

private def box30612_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram43_run0 0 0 8 9 (103251776723324) false).map Grid.toRows)
private def box30612_7_gram43_left : Option (Grid 12) := box30612_7_gram43_leftRows.map Grid.ofRows
private theorem box30612_7_gram43_left_eq : splitChild? row30612Orientation.signs box30612_7_gram43_run0 0 0 8 9 (103251776723324) false = box30612_7_gram43_left := by decide +kernel

private def box30612_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram43_run0 0 0 8 9 (103251776723324) true).map Grid.toRows)
private def box30612_7_gram43_right : Option (Grid 12) := box30612_7_gram43_rightRows.map Grid.ofRows
private theorem box30612_7_gram43_right_eq : splitChild? row30612Orientation.signs box30612_7_gram43_run0 0 0 8 9 (103251776723324) true = box30612_7_gram43_right := by decide +kernel

private def box30612_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram43_left.bind (run row30612Orientation.signs 8 0x316063b9b68363b986a7768486b9b398))).map Grid.toRows)
private def box30612_7_gram44_run0 : Option (Grid 12) := box30612_7_gram44_run0Rows.map Grid.ofRows
private theorem box30612_7_gram44_run0_eq : (box30612_7_gram43_left.bind (run row30612Orientation.signs 8 0x316063b9b68363b986a7768486b9b398)) = box30612_7_gram44_run0 := by decide +kernel

private theorem box30612_7_gram44_run : box30612_7_gram43_left.bind (run row30612Orientation.signs 8 0x316063b9b68363b986a7768486b9b398) = box30612_7_gram44_run0 :=
  box30612_7_gram44_run0_eq

private def box30612_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram44_run0 0 0 8 10 (-88248378702521) false).map Grid.toRows)
private def box30612_7_gram44_left : Option (Grid 12) := box30612_7_gram44_leftRows.map Grid.ofRows
private theorem box30612_7_gram44_left_eq : splitChild? row30612Orientation.signs box30612_7_gram44_run0 0 0 8 10 (-88248378702521) false = box30612_7_gram44_left := by decide +kernel

private def box30612_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram44_run0 0 0 8 10 (-88248378702521) true).map Grid.toRows)
private def box30612_7_gram44_right : Option (Grid 12) := box30612_7_gram44_rightRows.map Grid.ofRows
private theorem box30612_7_gram44_right_eq : splitChild? row30612Orientation.signs box30612_7_gram44_run0 0 0 8 10 (-88248378702521) true = box30612_7_gram44_right := by decide +kernel

private def box30612_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram44_left.bind (run row30612Orientation.signs 10 0x86a4865464535341543154b853b843b8b4a885a7))).map Grid.toRows)
private def box30612_7_gram45_run0 : Option (Grid 12) := box30612_7_gram45_run0Rows.map Grid.ofRows
private theorem box30612_7_gram45_run0_eq : (box30612_7_gram44_left.bind (run row30612Orientation.signs 10 0x86a4865464535341543154b853b843b8b4a885a7)) = box30612_7_gram45_run0 := by decide +kernel

private theorem box30612_7_gram45_run : box30612_7_gram44_left.bind (run row30612Orientation.signs 10 0x86a4865464535341543154b853b843b8b4a885a7) = box30612_7_gram45_run0 :=
  box30612_7_gram45_run0_eq

def box30612_7_gram45 : Tree 12 := .close 10 0x86a4865464535341543154b853b843b8b4a885a7
private theorem box30612_7_gram45_checked : box30612_7_gram45.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box30612_7_gram45_run (by decide +kernel)

private def box30612_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram44_right.bind (run row30612Orientation.signs 2 0x86a986a7))).map Grid.toRows)
private def box30612_7_gram46_run0 : Option (Grid 12) := box30612_7_gram46_run0Rows.map Grid.ofRows
private theorem box30612_7_gram46_run0_eq : (box30612_7_gram44_right.bind (run row30612Orientation.signs 2 0x86a986a7)) = box30612_7_gram46_run0 := by decide +kernel

private theorem box30612_7_gram46_run : box30612_7_gram44_right.bind (run row30612Orientation.signs 2 0x86a986a7) = box30612_7_gram46_run0 :=
  box30612_7_gram46_run0_eq

def box30612_7_gram46 : Tree 12 := .close 2 0x86a986a7
private theorem box30612_7_gram46_checked : box30612_7_gram46.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box30612_7_gram46_run (by decide +kernel)

def box30612_7_gram44 : Tree 12 := .split 8 0x316063b9b68363b986a7768486b9b398 8 10 (-88248378702521) box30612_7_gram45 box30612_7_gram46
private theorem box30612_7_gram44_checked : box30612_7_gram44.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box30612_7_gram44_run box30612_7_gram44_left_eq box30612_7_gram44_right_eq box30612_7_gram45_checked box30612_7_gram46_checked

private def box30612_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram43_right.bind (run row30612Orientation.signs 32 0xa18481939183a16391726152a3b131606130213031b8b1a82197b17581a471a4a1848193a16391636153537132b931b8b1a8b175917581a471a4a184a16391638163715395a2316063b986a7a287b6957684718486b982b995b853b8b398a398))).map Grid.toRows)
private def box30612_7_gram47_run0 : Option (Grid 12) := box30612_7_gram47_run0Rows.map Grid.ofRows
private theorem box30612_7_gram47_run0_eq : (box30612_7_gram43_right.bind (run row30612Orientation.signs 32 0xa18481939183a16391726152a3b131606130213031b8b1a82197b17581a471a4a1848193a16391636153537132b931b8b1a8b175917581a471a4a184a16391638163715395a2316063b986a7a287b6957684718486b982b995b853b8b398a398)) = box30612_7_gram47_run0 := by decide +kernel

private def box30612_7_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram47_run0.bind (run row30612Orientation.signs 16 0xa18481939183a16391726152a3b131606130213031b8b1a82197b17581a471a4))).map Grid.toRows)
private def box30612_7_gram47_run32 : Option (Grid 12) := box30612_7_gram47_run32Rows.map Grid.ofRows
private theorem box30612_7_gram47_run32_eq : (box30612_7_gram47_run0.bind (run row30612Orientation.signs 16 0xa18481939183a16391726152a3b131606130213031b8b1a82197b17581a471a4)) = box30612_7_gram47_run32 := by decide +kernel

private theorem box30612_7_gram47_run : box30612_7_gram43_right.bind (run row30612Orientation.signs 48 0xa18481939183a16391726152a3b131606130213031b8b1a82197b17581a471a4a1848193a16391636153537132b931b8b1a8b175917581a471a4a184a16391638163715395a2316063b986a7a287b6957684718486b982b995b853b8b398a398) = box30612_7_gram47_run32 :=
  run_from_eq row30612Orientation.signs 32 16 0xa18481939183a16391726152a3b131606130213031b8b1a82197b17581a471a4a1848193a16391636153537132b931b8b1a8b175917581a471a4a184a16391638163715395a2316063b986a7a287b6957684718486b982b995b853b8b398a398 box30612_7_gram47_run0_eq (box30612_7_gram47_run32_eq)

def box30612_7_gram47 : Tree 12 := .close 48 0xa18481939183a16391726152a3b131606130213031b8b1a82197b17581a471a4a1848193a16391636153537132b931b8b1a8b175917581a471a4a184a16391638163715395a2316063b986a7a287b6957684718486b982b995b853b8b398a398
private theorem box30612_7_gram47_checked : box30612_7_gram47.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box30612_7_gram47_run (by decide +kernel)

def box30612_7_gram43 : Tree 12 := .split 8 0xb69595b8b4a785bab7a874a873a885a7 8 9 (103251776723324) box30612_7_gram44 box30612_7_gram47
private theorem box30612_7_gram43_checked : box30612_7_gram43.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box30612_7_gram43_run box30612_7_gram43_left_eq box30612_7_gram43_right_eq box30612_7_gram44_checked box30612_7_gram47_checked

private def box30612_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram42_right.bind (run row30612Orientation.signs 11 0x86b9b6a786a7769494b8b4a8b4a74297b7a894a874a8))).map Grid.toRows)
private def box30612_7_gram48_run0 : Option (Grid 12) := box30612_7_gram48_run0Rows.map Grid.ofRows
private theorem box30612_7_gram48_run0_eq : (box30612_7_gram42_right.bind (run row30612Orientation.signs 11 0x86b9b6a786a7769494b8b4a8b4a74297b7a894a874a8)) = box30612_7_gram48_run0 := by decide +kernel

private theorem box30612_7_gram48_run : box30612_7_gram42_right.bind (run row30612Orientation.signs 11 0x86b9b6a786a7769494b8b4a8b4a74297b7a894a874a8) = box30612_7_gram48_run0 :=
  box30612_7_gram48_run0_eq

private def box30612_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram48_run0 0 0 8 9 (103251776723324) false).map Grid.toRows)
private def box30612_7_gram48_left : Option (Grid 12) := box30612_7_gram48_leftRows.map Grid.ofRows
private theorem box30612_7_gram48_left_eq : splitChild? row30612Orientation.signs box30612_7_gram48_run0 0 0 8 9 (103251776723324) false = box30612_7_gram48_left := by decide +kernel

private def box30612_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram48_run0 0 0 8 9 (103251776723324) true).map Grid.toRows)
private def box30612_7_gram48_right : Option (Grid 12) := box30612_7_gram48_rightRows.map Grid.ofRows
private theorem box30612_7_gram48_right_eq : splitChild? row30612Orientation.signs box30612_7_gram48_run0 0 0 8 9 (103251776723324) true = box30612_7_gram48_right := by decide +kernel

private def box30612_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram48_left.bind (run row30612Orientation.signs 1 0x86a9))).map Grid.toRows)
private def box30612_7_gram49_run0 : Option (Grid 12) := box30612_7_gram49_run0Rows.map Grid.ofRows
private theorem box30612_7_gram49_run0_eq : (box30612_7_gram48_left.bind (run row30612Orientation.signs 1 0x86a9)) = box30612_7_gram49_run0 := by decide +kernel

private theorem box30612_7_gram49_run : box30612_7_gram48_left.bind (run row30612Orientation.signs 1 0x86a9) = box30612_7_gram49_run0 :=
  box30612_7_gram49_run0_eq

def box30612_7_gram49 : Tree 12 := .close 1 0x86a9
private theorem box30612_7_gram49_checked : box30612_7_gram49.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram48_left = true :=
  Tree.checkToFrom_close_eq box30612_7_gram49_run (by decide +kernel)

private def box30612_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram48_right.bind (run row30612Orientation.signs 16 0x3210216531642164614364313160423063b932b9b6a943b8b4a8ba98b498b398))).map Grid.toRows)
private def box30612_7_gram50_run0 : Option (Grid 12) := box30612_7_gram50_run0Rows.map Grid.ofRows
private theorem box30612_7_gram50_run0_eq : (box30612_7_gram48_right.bind (run row30612Orientation.signs 16 0x3210216531642164614364313160423063b932b9b6a943b8b4a8ba98b498b398)) = box30612_7_gram50_run0 := by decide +kernel

private theorem box30612_7_gram50_run : box30612_7_gram48_right.bind (run row30612Orientation.signs 16 0x3210216531642164614364313160423063b932b9b6a943b8b4a8ba98b498b398) = box30612_7_gram50_run0 :=
  box30612_7_gram50_run0_eq

def box30612_7_gram50 : Tree 12 := .close 16 0x3210216531642164614364313160423063b932b9b6a943b8b4a8ba98b498b398
private theorem box30612_7_gram50_checked : box30612_7_gram50.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box30612_7_gram50_run (by decide +kernel)

def box30612_7_gram48 : Tree 12 := .split 11 0x86b9b6a786a7769494b8b4a8b4a74297b7a894a874a8 8 9 (103251776723324) box30612_7_gram49 box30612_7_gram50
private theorem box30612_7_gram48_checked : box30612_7_gram48.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram42_right = true :=
  Tree.checkToFrom_split_eq box30612_7_gram48_run box30612_7_gram48_left_eq box30612_7_gram48_right_eq box30612_7_gram49_checked box30612_7_gram50_checked

def box30612_7_gram42 : Tree 12 := .split 0 0x0 8 10 (-82842013571265) box30612_7_gram43 box30612_7_gram48
private theorem box30612_7_gram42_checked : box30612_7_gram42.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram40_right = true :=
  Tree.checkToFrom_split_eq box30612_7_gram42_run box30612_7_gram42_left_eq box30612_7_gram42_right_eq box30612_7_gram43_checked box30612_7_gram48_checked

def box30612_7_gram40 : Tree 12 := .split 1 0x82a7 8 9 (92612717514093) box30612_7_gram41 box30612_7_gram42
private theorem box30612_7_gram40_checked : box30612_7_gram40.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box30612_7_gram40_run box30612_7_gram40_left_eq box30612_7_gram40_right_eq box30612_7_gram41_checked box30612_7_gram42_checked

def box30612_7_gram20 : Tree 12 := .split 0 0x0 8 10 (-93654743833776) box30612_7_gram21 box30612_7_gram40
private theorem box30612_7_gram20_checked : box30612_7_gram20.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box30612_7_gram20_run box30612_7_gram20_left_eq box30612_7_gram20_right_eq box30612_7_gram21_checked box30612_7_gram40_checked

def box30612_7_gram18 : Tree 12 := .split 0 0x0 8 9 (71334599095632) box30612_7_gram19 box30612_7_gram20
private theorem box30612_7_gram18_checked : box30612_7_gram18.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box30612_7_gram18_run box30612_7_gram18_left_eq box30612_7_gram18_right_eq box30612_7_gram19_checked box30612_7_gram20_checked

private def box30612_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram17_right.bind (run row30612Orientation.signs 3 0x74a8a87474a8))).map Grid.toRows)
private def box30612_7_gram51_run0 : Option (Grid 12) := box30612_7_gram51_run0Rows.map Grid.ofRows
private theorem box30612_7_gram51_run0_eq : (box30612_7_gram17_right.bind (run row30612Orientation.signs 3 0x74a8a87474a8)) = box30612_7_gram51_run0 := by decide +kernel

private theorem box30612_7_gram51_run : box30612_7_gram17_right.bind (run row30612Orientation.signs 3 0x74a8a87474a8) = box30612_7_gram51_run0 :=
  box30612_7_gram51_run0_eq

def box30612_7_gram51 : Tree 12 := .close 3 0x74a8a87474a8
private theorem box30612_7_gram51_checked : box30612_7_gram51.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box30612_7_gram51_run (by decide +kernel)

def box30612_7_gram17 : Tree 12 := .split 0 0x0 8 10 (-72029283308754) box30612_7_gram18 box30612_7_gram51
private theorem box30612_7_gram17_checked : box30612_7_gram17.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box30612_7_gram17_run box30612_7_gram17_left_eq box30612_7_gram17_right_eq box30612_7_gram18_checked box30612_7_gram51_checked

private theorem box30612_7_gram52_run : box30612_7_gram16_right.bind (run row30612Orientation.signs 0 0x0) = box30612_7_gram16_right :=
  run_from_zero row30612Orientation.signs 0 box30612_7_gram16_right

private def box30612_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram16_right 0 0 8 10 (-72029283308754) false).map Grid.toRows)
private def box30612_7_gram52_left : Option (Grid 12) := box30612_7_gram52_leftRows.map Grid.ofRows
private theorem box30612_7_gram52_left_eq : splitChild? row30612Orientation.signs box30612_7_gram16_right 0 0 8 10 (-72029283308754) false = box30612_7_gram52_left := by decide +kernel

private def box30612_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram16_right 0 0 8 10 (-72029283308754) true).map Grid.toRows)
private def box30612_7_gram52_right : Option (Grid 12) := box30612_7_gram52_rightRows.map Grid.ofRows
private theorem box30612_7_gram52_right_eq : splitChild? row30612Orientation.signs box30612_7_gram16_right 0 0 8 10 (-72029283308754) true = box30612_7_gram52_right := by decide +kernel

private theorem box30612_7_gram53_run : box30612_7_gram52_left.bind (run row30612Orientation.signs 0 0x0) = box30612_7_gram52_left :=
  run_from_zero row30612Orientation.signs 0 box30612_7_gram52_left

private def box30612_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram52_left 0 0 8 9 (150635405232138) false).map Grid.toRows)
private def box30612_7_gram53_left : Option (Grid 12) := box30612_7_gram53_leftRows.map Grid.ofRows
private theorem box30612_7_gram53_left_eq : splitChild? row30612Orientation.signs box30612_7_gram52_left 0 0 8 9 (150635405232138) false = box30612_7_gram53_left := by decide +kernel

private def box30612_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram52_left 0 0 8 9 (150635405232138) true).map Grid.toRows)
private def box30612_7_gram53_right : Option (Grid 12) := box30612_7_gram53_rightRows.map Grid.ofRows
private theorem box30612_7_gram53_right_eq : splitChild? row30612Orientation.signs box30612_7_gram52_left 0 0 8 9 (150635405232138) true = box30612_7_gram53_right := by decide +kernel

private theorem box30612_7_gram54_run : box30612_7_gram53_left.bind (run row30612Orientation.signs 0 0x0) = box30612_7_gram53_left :=
  run_from_zero row30612Orientation.signs 0 box30612_7_gram53_left

private def box30612_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram53_left 0 0 8 10 (-93654743833776) false).map Grid.toRows)
private def box30612_7_gram54_left : Option (Grid 12) := box30612_7_gram54_leftRows.map Grid.ofRows
private theorem box30612_7_gram54_left_eq : splitChild? row30612Orientation.signs box30612_7_gram53_left 0 0 8 10 (-93654743833776) false = box30612_7_gram54_left := by decide +kernel

private def box30612_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram53_left 0 0 8 10 (-93654743833776) true).map Grid.toRows)
private def box30612_7_gram54_right : Option (Grid 12) := box30612_7_gram54_rightRows.map Grid.ofRows
private theorem box30612_7_gram54_right_eq : splitChild? row30612Orientation.signs box30612_7_gram53_left 0 0 8 10 (-93654743833776) true = box30612_7_gram54_right := by decide +kernel

private def box30612_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram54_left.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_7_gram55_run0 : Option (Grid 12) := box30612_7_gram55_run0Rows.map Grid.ofRows
private theorem box30612_7_gram55_run0_eq : (box30612_7_gram54_left.bind (run row30612Orientation.signs 1 0xa098)) = box30612_7_gram55_run0 := by decide +kernel

private theorem box30612_7_gram55_run : box30612_7_gram54_left.bind (run row30612Orientation.signs 1 0xa098) = box30612_7_gram55_run0 :=
  box30612_7_gram55_run0_eq

def box30612_7_gram55 : Tree 12 := .close 1 0xa098
private theorem box30612_7_gram55_checked : box30612_7_gram55.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram54_left = true :=
  Tree.checkToFrom_close_eq box30612_7_gram55_run (by decide +kernel)

private def box30612_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram54_right.bind (run row30612Orientation.signs 2 0x85ba85a7))).map Grid.toRows)
private def box30612_7_gram56_run0 : Option (Grid 12) := box30612_7_gram56_run0Rows.map Grid.ofRows
private theorem box30612_7_gram56_run0_eq : (box30612_7_gram54_right.bind (run row30612Orientation.signs 2 0x85ba85a7)) = box30612_7_gram56_run0 := by decide +kernel

private theorem box30612_7_gram56_run : box30612_7_gram54_right.bind (run row30612Orientation.signs 2 0x85ba85a7) = box30612_7_gram56_run0 :=
  box30612_7_gram56_run0_eq

private def box30612_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram56_run0 0 0 8 9 (132263120582346) false).map Grid.toRows)
private def box30612_7_gram56_left : Option (Grid 12) := box30612_7_gram56_leftRows.map Grid.ofRows
private theorem box30612_7_gram56_left_eq : splitChild? row30612Orientation.signs box30612_7_gram56_run0 0 0 8 9 (132263120582346) false = box30612_7_gram56_left := by decide +kernel

private def box30612_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram56_run0 0 0 8 9 (132263120582346) true).map Grid.toRows)
private def box30612_7_gram56_right : Option (Grid 12) := box30612_7_gram56_rightRows.map Grid.ofRows
private theorem box30612_7_gram56_right_eq : splitChild? row30612Orientation.signs box30612_7_gram56_run0 0 0 8 9 (132263120582346) true = box30612_7_gram56_right := by decide +kernel

private def box30612_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram56_left.bind (run row30612Orientation.signs 10 0x63b9b64376a263b9a287b64382b932b9b498b398))).map Grid.toRows)
private def box30612_7_gram57_run0 : Option (Grid 12) := box30612_7_gram57_run0Rows.map Grid.ofRows
private theorem box30612_7_gram57_run0_eq : (box30612_7_gram56_left.bind (run row30612Orientation.signs 10 0x63b9b64376a263b9a287b64382b932b9b498b398)) = box30612_7_gram57_run0 := by decide +kernel

private theorem box30612_7_gram57_run : box30612_7_gram56_left.bind (run row30612Orientation.signs 10 0x63b9b64376a263b9a287b64382b932b9b498b398) = box30612_7_gram57_run0 :=
  box30612_7_gram57_run0_eq

private def box30612_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram57_run0 0 0 8 10 (-82842013571265) false).map Grid.toRows)
private def box30612_7_gram57_left : Option (Grid 12) := box30612_7_gram57_leftRows.map Grid.ofRows
private theorem box30612_7_gram57_left_eq : splitChild? row30612Orientation.signs box30612_7_gram57_run0 0 0 8 10 (-82842013571265) false = box30612_7_gram57_left := by decide +kernel

private def box30612_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_7_gram57_run0 0 0 8 10 (-82842013571265) true).map Grid.toRows)
private def box30612_7_gram57_right : Option (Grid 12) := box30612_7_gram57_rightRows.map Grid.ofRows
private theorem box30612_7_gram57_right_eq : splitChild? row30612Orientation.signs box30612_7_gram57_run0 0 0 8 10 (-82842013571265) true = box30612_7_gram57_right := by decide +kernel

private def box30612_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram57_left.bind (run row30612Orientation.signs 20 0xa295a265a5845431316085ba63b995b853b885a754a7a596b69595a285ba95b874a853a885a7a287))).map Grid.toRows)
private def box30612_7_gram58_run0 : Option (Grid 12) := box30612_7_gram58_run0Rows.map Grid.ofRows
private theorem box30612_7_gram58_run0_eq : (box30612_7_gram57_left.bind (run row30612Orientation.signs 20 0xa295a265a5845431316085ba63b995b853b885a754a7a596b69595a285ba95b874a853a885a7a287)) = box30612_7_gram58_run0 := by decide +kernel

private theorem box30612_7_gram58_run : box30612_7_gram57_left.bind (run row30612Orientation.signs 20 0xa295a265a5845431316085ba63b995b853b885a754a7a596b69595a285ba95b874a853a885a7a287) = box30612_7_gram58_run0 :=
  box30612_7_gram58_run0_eq

def box30612_7_gram58 : Tree 12 := .close 20 0xa295a265a5845431316085ba63b995b853b885a754a7a596b69595a285ba95b874a853a885a7a287
private theorem box30612_7_gram58_checked : box30612_7_gram58.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram57_left = true :=
  Tree.checkToFrom_close_eq box30612_7_gram58_run (by decide +kernel)

private def box30612_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram57_right.bind (run row30612Orientation.signs 32 0x321032b9216521949264916431646453615391436143534154313160423063b994b853b843b8b4a8b4a754a74297b68385ba86b963b9b7a894a874a886a7b643))).map Grid.toRows)
private def box30612_7_gram59_run0 : Option (Grid 12) := box30612_7_gram59_run0Rows.map Grid.ofRows
private theorem box30612_7_gram59_run0_eq : (box30612_7_gram57_right.bind (run row30612Orientation.signs 32 0x321032b9216521949264916431646453615391436143534154313160423063b994b853b843b8b4a8b4a754a74297b68385ba86b963b9b7a894a874a886a7b643)) = box30612_7_gram59_run0 := by decide +kernel

private theorem box30612_7_gram59_run : box30612_7_gram57_right.bind (run row30612Orientation.signs 32 0x321032b9216521949264916431646453615391436143534154313160423063b994b853b843b8b4a8b4a754a74297b68385ba86b963b9b7a894a874a886a7b643) = box30612_7_gram59_run0 :=
  box30612_7_gram59_run0_eq

def box30612_7_gram59 : Tree 12 := .close 32 0x321032b9216521949264916431646453615391436143534154313160423063b994b853b843b8b4a8b4a754a74297b68385ba86b963b9b7a894a874a886a7b643
private theorem box30612_7_gram59_checked : box30612_7_gram59.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box30612_7_gram59_run (by decide +kernel)

def box30612_7_gram57 : Tree 12 := .split 10 0x63b9b64376a263b9a287b64382b932b9b498b398 8 10 (-82842013571265) box30612_7_gram58 box30612_7_gram59
private theorem box30612_7_gram57_checked : box30612_7_gram57.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram56_left = true :=
  Tree.checkToFrom_split_eq box30612_7_gram57_run box30612_7_gram57_left_eq box30612_7_gram57_right_eq box30612_7_gram58_checked box30612_7_gram59_checked

private def box30612_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram56_right.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_7_gram60_run0 : Option (Grid 12) := box30612_7_gram60_run0Rows.map Grid.ofRows
private theorem box30612_7_gram60_run0_eq : (box30612_7_gram56_right.bind (run row30612Orientation.signs 1 0xa098)) = box30612_7_gram60_run0 := by decide +kernel

private theorem box30612_7_gram60_run : box30612_7_gram56_right.bind (run row30612Orientation.signs 1 0xa098) = box30612_7_gram60_run0 :=
  box30612_7_gram60_run0_eq

def box30612_7_gram60 : Tree 12 := .close 1 0xa098
private theorem box30612_7_gram60_checked : box30612_7_gram60.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram56_right = true :=
  Tree.checkToFrom_close_eq box30612_7_gram60_run (by decide +kernel)

def box30612_7_gram56 : Tree 12 := .split 2 0x85ba85a7 8 9 (132263120582346) box30612_7_gram57 box30612_7_gram60
private theorem box30612_7_gram56_checked : box30612_7_gram56.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram54_right = true :=
  Tree.checkToFrom_split_eq box30612_7_gram56_run box30612_7_gram56_left_eq box30612_7_gram56_right_eq box30612_7_gram57_checked box30612_7_gram60_checked

def box30612_7_gram54 : Tree 12 := .split 0 0x0 8 10 (-93654743833776) box30612_7_gram55 box30612_7_gram56
private theorem box30612_7_gram54_checked : box30612_7_gram54.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram53_left = true :=
  Tree.checkToFrom_split_eq box30612_7_gram54_run box30612_7_gram54_left_eq box30612_7_gram54_right_eq box30612_7_gram55_checked box30612_7_gram56_checked

private def box30612_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram53_right.bind (run row30612Orientation.signs 1 0xa098))).map Grid.toRows)
private def box30612_7_gram61_run0 : Option (Grid 12) := box30612_7_gram61_run0Rows.map Grid.ofRows
private theorem box30612_7_gram61_run0_eq : (box30612_7_gram53_right.bind (run row30612Orientation.signs 1 0xa098)) = box30612_7_gram61_run0 := by decide +kernel

private theorem box30612_7_gram61_run : box30612_7_gram53_right.bind (run row30612Orientation.signs 1 0xa098) = box30612_7_gram61_run0 :=
  box30612_7_gram61_run0_eq

def box30612_7_gram61 : Tree 12 := .close 1 0xa098
private theorem box30612_7_gram61_checked : box30612_7_gram61.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram53_right = true :=
  Tree.checkToFrom_close_eq box30612_7_gram61_run (by decide +kernel)

def box30612_7_gram53 : Tree 12 := .split 0 0x0 8 9 (150635405232138) box30612_7_gram54 box30612_7_gram61
private theorem box30612_7_gram53_checked : box30612_7_gram53.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram52_left = true :=
  Tree.checkToFrom_split_eq box30612_7_gram53_run box30612_7_gram53_left_eq box30612_7_gram53_right_eq box30612_7_gram54_checked box30612_7_gram61_checked

private def box30612_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_7_gram52_right.bind (run row30612Orientation.signs 3 0x74a8a87474a8))).map Grid.toRows)
private def box30612_7_gram62_run0 : Option (Grid 12) := box30612_7_gram62_run0Rows.map Grid.ofRows
private theorem box30612_7_gram62_run0_eq : (box30612_7_gram52_right.bind (run row30612Orientation.signs 3 0x74a8a87474a8)) = box30612_7_gram62_run0 := by decide +kernel

private theorem box30612_7_gram62_run : box30612_7_gram52_right.bind (run row30612Orientation.signs 3 0x74a8a87474a8) = box30612_7_gram62_run0 :=
  box30612_7_gram62_run0_eq

def box30612_7_gram62 : Tree 12 := .close 3 0x74a8a87474a8
private theorem box30612_7_gram62_checked : box30612_7_gram62.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram52_right = true :=
  Tree.checkToFrom_close_eq box30612_7_gram62_run (by decide +kernel)

def box30612_7_gram52 : Tree 12 := .split 0 0x0 8 10 (-72029283308754) box30612_7_gram53 box30612_7_gram62
private theorem box30612_7_gram52_checked : box30612_7_gram52.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box30612_7_gram52_run box30612_7_gram52_left_eq box30612_7_gram52_right_eq box30612_7_gram53_checked box30612_7_gram62_checked

def box30612_7_gram16 : Tree 12 := .split 0 0x0 8 9 (113890835932555) box30612_7_gram17 box30612_7_gram52
theorem box30612_7_gram16_checked : box30612_7_gram16.checkToFrom row30612Orientation.signs (fun _ => false) box30612_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30612_7_gram16_run box30612_7_gram16_left_eq box30612_7_gram16_right_eq box30612_7_gram17_checked box30612_7_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
