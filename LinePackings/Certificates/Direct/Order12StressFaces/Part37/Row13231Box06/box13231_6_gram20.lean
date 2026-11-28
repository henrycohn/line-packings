module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box06.Bounds

/-! # Gram checks for row 13231 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13231_6_gram20_run : box13231_6_gram0_right.bind (run row13231Orientation.signs 0 0x0) = box13231_6_gram0_right :=
  run_from_zero row13231Orientation.signs 0 box13231_6_gram0_right

private def box13231_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram0_right 0 0 3 4 (113065928756824) false).map Grid.toRows)
private def box13231_6_gram20_left : Option (Grid 12) := box13231_6_gram20_leftRows.map Grid.ofRows
private theorem box13231_6_gram20_left_eq : splitChild? row13231Orientation.signs box13231_6_gram0_right 0 0 3 4 (113065928756824) false = box13231_6_gram20_left := by decide +kernel

private def box13231_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram0_right 0 0 3 4 (113065928756824) true).map Grid.toRows)
private def box13231_6_gram20_right : Option (Grid 12) := box13231_6_gram20_rightRows.map Grid.ofRows
private theorem box13231_6_gram20_right_eq : splitChild? row13231Orientation.signs box13231_6_gram0_right 0 0 3 4 (113065928756824) true = box13231_6_gram20_right := by decide +kernel

private theorem box13231_6_gram21_run : box13231_6_gram20_left.bind (run row13231Orientation.signs 0 0x0) = box13231_6_gram20_left :=
  run_from_zero row13231Orientation.signs 0 box13231_6_gram20_left

private def box13231_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram20_left 0 0 4 7 (-66641564686245) false).map Grid.toRows)
private def box13231_6_gram21_left : Option (Grid 12) := box13231_6_gram21_leftRows.map Grid.ofRows
private theorem box13231_6_gram21_left_eq : splitChild? row13231Orientation.signs box13231_6_gram20_left 0 0 4 7 (-66641564686245) false = box13231_6_gram21_left := by decide +kernel

private def box13231_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram20_left 0 0 4 7 (-66641564686245) true).map Grid.toRows)
private def box13231_6_gram21_right : Option (Grid 12) := box13231_6_gram21_rightRows.map Grid.ofRows
private theorem box13231_6_gram21_right_eq : splitChild? row13231Orientation.signs box13231_6_gram20_left 0 0 4 7 (-66641564686245) true = box13231_6_gram21_right := by decide +kernel

private def box13231_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram21_left.bind (run row13231Orientation.signs 1 0x6497))).map Grid.toRows)
private def box13231_6_gram22_run0 : Option (Grid 12) := box13231_6_gram22_run0Rows.map Grid.ofRows
private theorem box13231_6_gram22_run0_eq : (box13231_6_gram21_left.bind (run row13231Orientation.signs 1 0x6497)) = box13231_6_gram22_run0 := by decide +kernel

private theorem box13231_6_gram22_run : box13231_6_gram21_left.bind (run row13231Orientation.signs 1 0x6497) = box13231_6_gram22_run0 :=
  box13231_6_gram22_run0_eq

private def box13231_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram22_run0 0 0 3 4 (66565018421401) false).map Grid.toRows)
private def box13231_6_gram22_left : Option (Grid 12) := box13231_6_gram22_leftRows.map Grid.ofRows
private theorem box13231_6_gram22_left_eq : splitChild? row13231Orientation.signs box13231_6_gram22_run0 0 0 3 4 (66565018421401) false = box13231_6_gram22_left := by decide +kernel

private def box13231_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram22_run0 0 0 3 4 (66565018421401) true).map Grid.toRows)
private def box13231_6_gram22_right : Option (Grid 12) := box13231_6_gram22_rightRows.map Grid.ofRows
private theorem box13231_6_gram22_right_eq : splitChild? row13231Orientation.signs box13231_6_gram22_run0 0 0 3 4 (66565018421401) true = box13231_6_gram22_right := by decide +kernel

private theorem box13231_6_gram23_run : box13231_6_gram22_left.bind (run row13231Orientation.signs 0 0x0) = box13231_6_gram22_left :=
  run_from_zero row13231Orientation.signs 0 box13231_6_gram22_left

private def box13231_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram22_left 0 0 4 7 (-89930292986378) false).map Grid.toRows)
private def box13231_6_gram23_left : Option (Grid 12) := box13231_6_gram23_leftRows.map Grid.ofRows
private theorem box13231_6_gram23_left_eq : splitChild? row13231Orientation.signs box13231_6_gram22_left 0 0 4 7 (-89930292986378) false = box13231_6_gram23_left := by decide +kernel

private def box13231_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram22_left 0 0 4 7 (-89930292986378) true).map Grid.toRows)
private def box13231_6_gram23_right : Option (Grid 12) := box13231_6_gram23_rightRows.map Grid.ofRows
private theorem box13231_6_gram23_right_eq : splitChild? row13231Orientation.signs box13231_6_gram22_left 0 0 4 7 (-89930292986378) true = box13231_6_gram23_right := by decide +kernel

private def box13231_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram23_left.bind (run row13231Orientation.signs 7 0xa3b4b17454b3a9b7b1a76497ba74))).map Grid.toRows)
private def box13231_6_gram24_run0 : Option (Grid 12) := box13231_6_gram24_run0Rows.map Grid.ofRows
private theorem box13231_6_gram24_run0_eq : (box13231_6_gram23_left.bind (run row13231Orientation.signs 7 0xa3b4b17454b3a9b7b1a76497ba74)) = box13231_6_gram24_run0 := by decide +kernel

private theorem box13231_6_gram24_run : box13231_6_gram23_left.bind (run row13231Orientation.signs 7 0xa3b4b17454b3a9b7b1a76497ba74) = box13231_6_gram24_run0 :=
  box13231_6_gram24_run0_eq

private def box13231_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram24_run0 0 0 3 4 (43314563253689) false).map Grid.toRows)
private def box13231_6_gram24_left : Option (Grid 12) := box13231_6_gram24_leftRows.map Grid.ofRows
private theorem box13231_6_gram24_left_eq : splitChild? row13231Orientation.signs box13231_6_gram24_run0 0 0 3 4 (43314563253689) false = box13231_6_gram24_left := by decide +kernel

private def box13231_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram24_run0 0 0 3 4 (43314563253689) true).map Grid.toRows)
private def box13231_6_gram24_right : Option (Grid 12) := box13231_6_gram24_rightRows.map Grid.ofRows
private theorem box13231_6_gram24_right_eq : splitChild? row13231Orientation.signs box13231_6_gram24_run0 0 0 3 4 (43314563253689) true = box13231_6_gram24_right := by decide +kernel

private def box13231_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram24_left.bind (run row13231Orientation.signs 15 0x504354b37043b3a7a35454b370b3b043a5b7b3a7a3747543b04190414031))).map Grid.toRows)
private def box13231_6_gram25_run0 : Option (Grid 12) := box13231_6_gram25_run0Rows.map Grid.ofRows
private theorem box13231_6_gram25_run0_eq : (box13231_6_gram24_left.bind (run row13231Orientation.signs 15 0x504354b37043b3a7a35454b370b3b043a5b7b3a7a3747543b04190414031)) = box13231_6_gram25_run0 := by decide +kernel

private theorem box13231_6_gram25_run : box13231_6_gram24_left.bind (run row13231Orientation.signs 15 0x504354b37043b3a7a35454b370b3b043a5b7b3a7a3747543b04190414031) = box13231_6_gram25_run0 :=
  box13231_6_gram25_run0_eq

private def box13231_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram25_run0 0 0 4 7 (-101574657136445) false).map Grid.toRows)
private def box13231_6_gram25_left : Option (Grid 12) := box13231_6_gram25_leftRows.map Grid.ofRows
private theorem box13231_6_gram25_left_eq : splitChild? row13231Orientation.signs box13231_6_gram25_run0 0 0 4 7 (-101574657136445) false = box13231_6_gram25_left := by decide +kernel

private def box13231_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram25_run0 0 0 4 7 (-101574657136445) true).map Grid.toRows)
private def box13231_6_gram25_right : Option (Grid 12) := box13231_6_gram25_rightRows.map Grid.ofRows
private theorem box13231_6_gram25_right_eq : splitChild? row13231Orientation.signs box13231_6_gram25_run0 0 0 4 7 (-101574657136445) true = box13231_6_gram25_right := by decide +kernel

private def box13231_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram25_left.bind (run row13231Orientation.signs 32 0x807676a48694769084906490647060b94098b0a790a6a096a0b4b0436052b3a7b0a7a3b4a0b4b6a476a465a454b3b0439071a5b7b3a76497a3b4b9a4ba74a974917484737543))).map Grid.toRows)
private def box13231_6_gram26_run0 : Option (Grid 12) := box13231_6_gram26_run0Rows.map Grid.ofRows
private theorem box13231_6_gram26_run0_eq : (box13231_6_gram25_left.bind (run row13231Orientation.signs 32 0x807676a48694769084906490647060b94098b0a790a6a096a0b4b0436052b3a7b0a7a3b4a0b4b6a476a465a454b3b0439071a5b7b3a76497a3b4b9a4ba74a974917484737543)) = box13231_6_gram26_run0 := by decide +kernel

private def box13231_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram26_run0.bind (run row13231Orientation.signs 3 0x807676a48694))).map Grid.toRows)
private def box13231_6_gram26_run32 : Option (Grid 12) := box13231_6_gram26_run32Rows.map Grid.ofRows
private theorem box13231_6_gram26_run32_eq : (box13231_6_gram26_run0.bind (run row13231Orientation.signs 3 0x807676a48694)) = box13231_6_gram26_run32 := by decide +kernel

private theorem box13231_6_gram26_run : box13231_6_gram25_left.bind (run row13231Orientation.signs 35 0x807676a48694769084906490647060b94098b0a790a6a096a0b4b0436052b3a7b0a7a3b4a0b4b6a476a465a454b3b0439071a5b7b3a76497a3b4b9a4ba74a974917484737543) = box13231_6_gram26_run32 :=
  run_from_eq row13231Orientation.signs 32 3 0x807676a48694769084906490647060b94098b0a790a6a096a0b4b0436052b3a7b0a7a3b4a0b4b6a476a465a454b3b0439071a5b7b3a76497a3b4b9a4ba74a974917484737543 box13231_6_gram26_run0_eq (box13231_6_gram26_run32_eq)

def box13231_6_gram26 : Tree 12 := .close 35 0x807676a48694769084906490647060b94098b0a790a6a096a0b4b0436052b3a7b0a7a3b4a0b4b6a476a465a454b3b0439071a5b7b3a76497a3b4b9a4ba74a974917484737543
private theorem box13231_6_gram26_checked : box13231_6_gram26.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box13231_6_gram26_run (by decide +kernel)

private def box13231_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram25_right.bind (run row13231Orientation.signs 32 0x9076908476a176908490978061706120409860a790a6a0966052a0719071a1b4a0b476a465a4619454b371838143407164a9a5b7b3a75384ba74a974a374b1749174907484737543704350434071))).map Grid.toRows)
private def box13231_6_gram27_run0 : Option (Grid 12) := box13231_6_gram27_run0Rows.map Grid.ofRows
private theorem box13231_6_gram27_run0_eq : (box13231_6_gram25_right.bind (run row13231Orientation.signs 32 0x9076908476a176908490978061706120409860a790a6a0966052a0719071a1b4a0b476a465a4619454b371838143407164a9a5b7b3a75384ba74a974a374b1749174907484737543704350434071)) = box13231_6_gram27_run0 := by decide +kernel

private def box13231_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram27_run0.bind (run row13231Orientation.signs 7 0x9076908476a17690849097806170))).map Grid.toRows)
private def box13231_6_gram27_run32 : Option (Grid 12) := box13231_6_gram27_run32Rows.map Grid.ofRows
private theorem box13231_6_gram27_run32_eq : (box13231_6_gram27_run0.bind (run row13231Orientation.signs 7 0x9076908476a17690849097806170)) = box13231_6_gram27_run32 := by decide +kernel

private theorem box13231_6_gram27_run : box13231_6_gram25_right.bind (run row13231Orientation.signs 39 0x9076908476a176908490978061706120409860a790a6a0966052a0719071a1b4a0b476a465a4619454b371838143407164a9a5b7b3a75384ba74a974a374b1749174907484737543704350434071) = box13231_6_gram27_run32 :=
  run_from_eq row13231Orientation.signs 32 7 0x9076908476a176908490978061706120409860a790a6a0966052a0719071a1b4a0b476a465a4619454b371838143407164a9a5b7b3a75384ba74a974a374b1749174907484737543704350434071 box13231_6_gram27_run0_eq (box13231_6_gram27_run32_eq)

def box13231_6_gram27 : Tree 12 := .close 39 0x9076908476a176908490978061706120409860a790a6a0966052a0719071a1b4a0b476a465a4619454b371838143407164a9a5b7b3a75384ba74a974a374b1749174907484737543704350434071
private theorem box13231_6_gram27_checked : box13231_6_gram27.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box13231_6_gram27_run (by decide +kernel)

def box13231_6_gram25 : Tree 12 := .split 15 0x504354b37043b3a7a35454b370b3b043a5b7b3a7a3747543b04190414031 4 7 (-101574657136445) box13231_6_gram26 box13231_6_gram27
private theorem box13231_6_gram25_checked : box13231_6_gram25.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box13231_6_gram25_run box13231_6_gram25_left_eq box13231_6_gram25_right_eq box13231_6_gram26_checked box13231_6_gram27_checked

private def box13231_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram24_right.bind (run row13231Orientation.signs 15 0x6052504354b3b3a7a3b4a0b45140b3a770b4a374b0435043b04190414031))).map Grid.toRows)
private def box13231_6_gram28_run0 : Option (Grid 12) := box13231_6_gram28_run0Rows.map Grid.ofRows
private theorem box13231_6_gram28_run0_eq : (box13231_6_gram24_right.bind (run row13231Orientation.signs 15 0x6052504354b3b3a7a3b4a0b45140b3a770b4a374b0435043b04190414031)) = box13231_6_gram28_run0 := by decide +kernel

private theorem box13231_6_gram28_run : box13231_6_gram24_right.bind (run row13231Orientation.signs 15 0x6052504354b3b3a7a3b4a0b45140b3a770b4a374b0435043b04190414031) = box13231_6_gram28_run0 :=
  box13231_6_gram28_run0_eq

private def box13231_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram28_run0 0 0 4 7 (-101574657136445) false).map Grid.toRows)
private def box13231_6_gram28_left : Option (Grid 12) := box13231_6_gram28_leftRows.map Grid.ofRows
private theorem box13231_6_gram28_left_eq : splitChild? row13231Orientation.signs box13231_6_gram28_run0 0 0 4 7 (-101574657136445) false = box13231_6_gram28_left := by decide +kernel

private def box13231_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram28_run0 0 0 4 7 (-101574657136445) true).map Grid.toRows)
private def box13231_6_gram28_right : Option (Grid 12) := box13231_6_gram28_rightRows.map Grid.ofRows
private theorem box13231_6_gram28_right_eq : splitChild? row13231Orientation.signs box13231_6_gram28_run0 0 0 4 7 (-101574657136445) true = box13231_6_gram28_right := by decide +kernel

private def box13231_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram28_left.bind (run row13231Orientation.signs 21 0x409890a6605260b990a6a0b4b6a465a454b3b0438043a5b7b3a76497b9a4ba74a9749074847375437043))).map Grid.toRows)
private def box13231_6_gram29_run0 : Option (Grid 12) := box13231_6_gram29_run0Rows.map Grid.ofRows
private theorem box13231_6_gram29_run0_eq : (box13231_6_gram28_left.bind (run row13231Orientation.signs 21 0x409890a6605260b990a6a0b4b6a465a454b3b0438043a5b7b3a76497b9a4ba74a9749074847375437043)) = box13231_6_gram29_run0 := by decide +kernel

private theorem box13231_6_gram29_run : box13231_6_gram28_left.bind (run row13231Orientation.signs 21 0x409890a6605260b990a6a0b4b6a465a454b3b0438043a5b7b3a76497b9a4ba74a9749074847375437043) = box13231_6_gram29_run0 :=
  box13231_6_gram29_run0_eq

def box13231_6_gram29 : Tree 12 := .close 21 0x409890a6605260b990a6a0b4b6a465a454b3b0438043a5b7b3a76497b9a4ba74a9749074847375437043
private theorem box13231_6_gram29_checked : box13231_6_gram29.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box13231_6_gram29_run (by decide +kernel)

private def box13231_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram28_right.bind (run row13231Orientation.signs 32 0xa29692a4a2b3b25342533240b3a742a6a296425192b0b250215090a6a3b45143b043504360b9b3a790a6a3b4a0b4b6a454b3b04364a9b3a792a6b9a4ba74a974a374a07490747043))).map Grid.toRows)
private def box13231_6_gram30_run0 : Option (Grid 12) := box13231_6_gram30_run0Rows.map Grid.ofRows
private theorem box13231_6_gram30_run0_eq : (box13231_6_gram28_right.bind (run row13231Orientation.signs 32 0xa29692a4a2b3b25342533240b3a742a6a296425192b0b250215090a6a3b45143b043504360b9b3a790a6a3b4a0b4b6a454b3b04364a9b3a792a6b9a4ba74a974a374a07490747043)) = box13231_6_gram30_run0 := by decide +kernel

private def box13231_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram30_run0.bind (run row13231Orientation.signs 4 0xa29692a4a2b3b253))).map Grid.toRows)
private def box13231_6_gram30_run32 : Option (Grid 12) := box13231_6_gram30_run32Rows.map Grid.ofRows
private theorem box13231_6_gram30_run32_eq : (box13231_6_gram30_run0.bind (run row13231Orientation.signs 4 0xa29692a4a2b3b253)) = box13231_6_gram30_run32 := by decide +kernel

private theorem box13231_6_gram30_run : box13231_6_gram28_right.bind (run row13231Orientation.signs 36 0xa29692a4a2b3b25342533240b3a742a6a296425192b0b250215090a6a3b45143b043504360b9b3a790a6a3b4a0b4b6a454b3b04364a9b3a792a6b9a4ba74a974a374a07490747043) = box13231_6_gram30_run32 :=
  run_from_eq row13231Orientation.signs 32 4 0xa29692a4a2b3b25342533240b3a742a6a296425192b0b250215090a6a3b45143b043504360b9b3a790a6a3b4a0b4b6a454b3b04364a9b3a792a6b9a4ba74a974a374a07490747043 box13231_6_gram30_run0_eq (box13231_6_gram30_run32_eq)

def box13231_6_gram30 : Tree 12 := .close 36 0xa29692a4a2b3b25342533240b3a742a6a296425192b0b250215090a6a3b45143b043504360b9b3a790a6a3b4a0b4b6a454b3b04364a9b3a792a6b9a4ba74a974a374a07490747043
private theorem box13231_6_gram30_checked : box13231_6_gram30.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box13231_6_gram30_run (by decide +kernel)

def box13231_6_gram28 : Tree 12 := .split 15 0x6052504354b3b3a7a3b4a0b45140b3a770b4a374b0435043b04190414031 4 7 (-101574657136445) box13231_6_gram29 box13231_6_gram30
private theorem box13231_6_gram28_checked : box13231_6_gram28.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box13231_6_gram28_run box13231_6_gram28_left_eq box13231_6_gram28_right_eq box13231_6_gram29_checked box13231_6_gram30_checked

def box13231_6_gram24 : Tree 12 := .split 7 0xa3b4b17454b3a9b7b1a76497ba74 3 4 (43314563253689) box13231_6_gram25 box13231_6_gram28
private theorem box13231_6_gram24_checked : box13231_6_gram24.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box13231_6_gram24_run box13231_6_gram24_left_eq box13231_6_gram24_right_eq box13231_6_gram25_checked box13231_6_gram28_checked

private def box13231_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram23_right.bind (run row13231Orientation.signs 7 0xa974b174a9b7b1a7a3b4ba749174))).map Grid.toRows)
private def box13231_6_gram31_run0 : Option (Grid 12) := box13231_6_gram31_run0Rows.map Grid.ofRows
private theorem box13231_6_gram31_run0_eq : (box13231_6_gram23_right.bind (run row13231Orientation.signs 7 0xa974b174a9b7b1a7a3b4ba749174)) = box13231_6_gram31_run0 := by decide +kernel

private theorem box13231_6_gram31_run : box13231_6_gram23_right.bind (run row13231Orientation.signs 7 0xa974b174a9b7b1a7a3b4ba749174) = box13231_6_gram31_run0 :=
  box13231_6_gram31_run0_eq

private def box13231_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram31_run0 0 0 3 4 (43314563253689) false).map Grid.toRows)
private def box13231_6_gram31_left : Option (Grid 12) := box13231_6_gram31_leftRows.map Grid.ofRows
private theorem box13231_6_gram31_left_eq : splitChild? row13231Orientation.signs box13231_6_gram31_run0 0 0 3 4 (43314563253689) false = box13231_6_gram31_left := by decide +kernel

private def box13231_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram31_run0 0 0 3 4 (43314563253689) true).map Grid.toRows)
private def box13231_6_gram31_right : Option (Grid 12) := box13231_6_gram31_rightRows.map Grid.ofRows
private theorem box13231_6_gram31_right_eq : splitChild? row13231Orientation.signs box13231_6_gram31_run0 0 0 3 4 (43314563253689) true = box13231_6_gram31_right := by decide +kernel

private def box13231_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram31_left.bind (run row13231Orientation.signs 32 0x6052a5b775435043907140715198538454b3704340717183a0739743954391438143704370b964a8b3a7a3945384937454b384738453b0439341b04190414031))).map Grid.toRows)
private def box13231_6_gram32_run0 : Option (Grid 12) := box13231_6_gram32_run0Rows.map Grid.ofRows
private theorem box13231_6_gram32_run0_eq : (box13231_6_gram31_left.bind (run row13231Orientation.signs 32 0x6052a5b775435043907140715198538454b3704340717183a0739743954391438143704370b964a8b3a7a3945384937454b384738453b0439341b04190414031)) = box13231_6_gram32_run0 := by decide +kernel

private theorem box13231_6_gram32_run : box13231_6_gram31_left.bind (run row13231Orientation.signs 32 0x6052a5b775435043907140715198538454b3704340717183a0739743954391438143704370b964a8b3a7a3945384937454b384738453b0439341b04190414031) = box13231_6_gram32_run0 :=
  box13231_6_gram32_run0_eq

private def box13231_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram32_run0 0 0 4 7 (-78285928836312) false).map Grid.toRows)
private def box13231_6_gram32_left : Option (Grid 12) := box13231_6_gram32_leftRows.map Grid.ofRows
private theorem box13231_6_gram32_left_eq : splitChild? row13231Orientation.signs box13231_6_gram32_run0 0 0 4 7 (-78285928836312) false = box13231_6_gram32_left := by decide +kernel

private def box13231_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram32_run0 0 0 4 7 (-78285928836312) true).map Grid.toRows)
private def box13231_6_gram32_right : Option (Grid 12) := box13231_6_gram32_rightRows.map Grid.ofRows
private theorem box13231_6_gram32_right_eq : splitChild? row13231Orientation.signs box13231_6_gram32_run0 0 0 4 7 (-78285928836312) true = box13231_6_gram32_right := by decide +kernel

private def box13231_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram32_left.bind (run row13231Orientation.signs 26 0x409840a790a6a0966074605276a1612076a465a4619454b3215064a95198a5b7b3a7a1b495a4a394ba74a974b1745174a0747543))).map Grid.toRows)
private def box13231_6_gram33_run0 : Option (Grid 12) := box13231_6_gram33_run0Rows.map Grid.ofRows
private theorem box13231_6_gram33_run0_eq : (box13231_6_gram32_left.bind (run row13231Orientation.signs 26 0x409840a790a6a0966074605276a1612076a465a4619454b3215064a95198a5b7b3a7a1b495a4a394ba74a974b1745174a0747543)) = box13231_6_gram33_run0 := by decide +kernel

private theorem box13231_6_gram33_run : box13231_6_gram32_left.bind (run row13231Orientation.signs 26 0x409840a790a6a0966074605276a1612076a465a4619454b3215064a95198a5b7b3a7a1b495a4a394ba74a974b1745174a0747543) = box13231_6_gram33_run0 :=
  box13231_6_gram33_run0_eq

def box13231_6_gram33 : Tree 12 := .close 26 0x409840a790a6a0966074605276a1612076a465a4619454b3215064a95198a5b7b3a7a1b495a4a394ba74a974b1745174a0747543
private theorem box13231_6_gram33_checked : box13231_6_gram33.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box13231_6_gram33_run (by decide +kernel)

private def box13231_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram32_right.bind (run row13231Orientation.signs 6 0x548384734385538453748473))).map Grid.toRows)
private def box13231_6_gram34_run0 : Option (Grid 12) := box13231_6_gram34_run0Rows.map Grid.ofRows
private theorem box13231_6_gram34_run0_eq : (box13231_6_gram32_right.bind (run row13231Orientation.signs 6 0x548384734385538453748473)) = box13231_6_gram34_run0 := by decide +kernel

private theorem box13231_6_gram34_run : box13231_6_gram32_right.bind (run row13231Orientation.signs 6 0x548384734385538453748473) = box13231_6_gram34_run0 :=
  box13231_6_gram34_run0_eq

def box13231_6_gram34 : Tree 12 := .close 6 0x548384734385538453748473
private theorem box13231_6_gram34_checked : box13231_6_gram34.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box13231_6_gram34_run (by decide +kernel)

def box13231_6_gram32 : Tree 12 := .split 32 0x6052a5b775435043907140715198538454b3704340717183a0739743954391438143704370b964a8b3a7a3945384937454b384738453b0439341b04190414031 4 7 (-78285928836312) box13231_6_gram33 box13231_6_gram34
private theorem box13231_6_gram32_checked : box13231_6_gram32.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box13231_6_gram32_run box13231_6_gram32_left_eq box13231_6_gram32_right_eq box13231_6_gram33_checked box13231_6_gram34_checked

private def box13231_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram31_right.bind (run row13231Orientation.signs 15 0x60525043a0b454b3b3a7a3946394937464a89384a3748473b04190414031))).map Grid.toRows)
private def box13231_6_gram35_run0 : Option (Grid 12) := box13231_6_gram35_run0Rows.map Grid.ofRows
private theorem box13231_6_gram35_run0_eq : (box13231_6_gram31_right.bind (run row13231Orientation.signs 15 0x60525043a0b454b3b3a7a3946394937464a89384a3748473b04190414031)) = box13231_6_gram35_run0 := by decide +kernel

private theorem box13231_6_gram35_run : box13231_6_gram31_right.bind (run row13231Orientation.signs 15 0x60525043a0b454b3b3a7a3946394937464a89384a3748473b04190414031) = box13231_6_gram35_run0 :=
  box13231_6_gram35_run0_eq

private def box13231_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram35_run0 0 0 4 7 (-78285928836312) false).map Grid.toRows)
private def box13231_6_gram35_left : Option (Grid 12) := box13231_6_gram35_leftRows.map Grid.ofRows
private theorem box13231_6_gram35_left_eq : splitChild? row13231Orientation.signs box13231_6_gram35_run0 0 0 4 7 (-78285928836312) false = box13231_6_gram35_left := by decide +kernel

private def box13231_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram35_run0 0 0 4 7 (-78285928836312) true).map Grid.toRows)
private def box13231_6_gram35_right : Option (Grid 12) := box13231_6_gram35_rightRows.map Grid.ofRows
private theorem box13231_6_gram35_right_eq : splitChild? row13231Orientation.signs box13231_6_gram35_run0 0 0 4 7 (-78285928836312) true = box13231_6_gram35_right := by decide +kernel

private def box13231_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram35_left.bind (run row13231Orientation.signs 28 0x90a6a09660949084a97480438490974090a6a09660b990a6605260745043b6a476a454b3b04364a9b3a7b9a4ba74a974a374a07490747043))).map Grid.toRows)
private def box13231_6_gram36_run0 : Option (Grid 12) := box13231_6_gram36_run0Rows.map Grid.ofRows
private theorem box13231_6_gram36_run0_eq : (box13231_6_gram35_left.bind (run row13231Orientation.signs 28 0x90a6a09660949084a97480438490974090a6a09660b990a6605260745043b6a476a454b3b04364a9b3a7b9a4ba74a974a374a07490747043)) = box13231_6_gram36_run0 := by decide +kernel

private theorem box13231_6_gram36_run : box13231_6_gram35_left.bind (run row13231Orientation.signs 28 0x90a6a09660949084a97480438490974090a6a09660b990a6605260745043b6a476a454b3b04364a9b3a7b9a4ba74a974a374a07490747043) = box13231_6_gram36_run0 :=
  box13231_6_gram36_run0_eq

def box13231_6_gram36 : Tree 12 := .close 28 0x90a6a09660949084a97480438490974090a6a09660b990a6605260745043b6a476a454b3b04364a9b3a7b9a4ba74a974a374a07490747043
private theorem box13231_6_gram36_checked : box13231_6_gram36.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box13231_6_gram36_run (by decide +kernel)

private def box13231_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram35_right.bind (run row13231Orientation.signs 20 0xb052b29090a6a09660a3b04363b9b3a792a690a6b9a4b6a4a394ba74a974a3749374a07490747043))).map Grid.toRows)
private def box13231_6_gram37_run0 : Option (Grid 12) := box13231_6_gram37_run0Rows.map Grid.ofRows
private theorem box13231_6_gram37_run0_eq : (box13231_6_gram35_right.bind (run row13231Orientation.signs 20 0xb052b29090a6a09660a3b04363b9b3a792a690a6b9a4b6a4a394ba74a974a3749374a07490747043)) = box13231_6_gram37_run0 := by decide +kernel

private theorem box13231_6_gram37_run : box13231_6_gram35_right.bind (run row13231Orientation.signs 20 0xb052b29090a6a09660a3b04363b9b3a792a690a6b9a4b6a4a394ba74a974a3749374a07490747043) = box13231_6_gram37_run0 :=
  box13231_6_gram37_run0_eq

def box13231_6_gram37 : Tree 12 := .close 20 0xb052b29090a6a09660a3b04363b9b3a792a690a6b9a4b6a4a394ba74a974a3749374a07490747043
private theorem box13231_6_gram37_checked : box13231_6_gram37.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box13231_6_gram37_run (by decide +kernel)

def box13231_6_gram35 : Tree 12 := .split 15 0x60525043a0b454b3b3a7a3946394937464a89384a3748473b04190414031 4 7 (-78285928836312) box13231_6_gram36 box13231_6_gram37
private theorem box13231_6_gram35_checked : box13231_6_gram35.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box13231_6_gram35_run box13231_6_gram35_left_eq box13231_6_gram35_right_eq box13231_6_gram36_checked box13231_6_gram37_checked

def box13231_6_gram31 : Tree 12 := .split 7 0xa974b174a9b7b1a7a3b4ba749174 3 4 (43314563253689) box13231_6_gram32 box13231_6_gram35
private theorem box13231_6_gram31_checked : box13231_6_gram31.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box13231_6_gram31_run box13231_6_gram31_left_eq box13231_6_gram31_right_eq box13231_6_gram32_checked box13231_6_gram35_checked

def box13231_6_gram23 : Tree 12 := .split 0 0x0 4 7 (-89930292986378) box13231_6_gram24 box13231_6_gram31
private theorem box13231_6_gram23_checked : box13231_6_gram23.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box13231_6_gram23_run box13231_6_gram23_left_eq box13231_6_gram23_right_eq box13231_6_gram24_checked box13231_6_gram31_checked

private theorem box13231_6_gram38_run : box13231_6_gram22_right.bind (run row13231Orientation.signs 0 0x0) = box13231_6_gram22_right :=
  run_from_zero row13231Orientation.signs 0 box13231_6_gram22_right

private def box13231_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram22_right 0 0 4 7 (-89930292986378) false).map Grid.toRows)
private def box13231_6_gram38_left : Option (Grid 12) := box13231_6_gram38_leftRows.map Grid.ofRows
private theorem box13231_6_gram38_left_eq : splitChild? row13231Orientation.signs box13231_6_gram22_right 0 0 4 7 (-89930292986378) false = box13231_6_gram38_left := by decide +kernel

private def box13231_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram22_right 0 0 4 7 (-89930292986378) true).map Grid.toRows)
private def box13231_6_gram38_right : Option (Grid 12) := box13231_6_gram38_rightRows.map Grid.ofRows
private theorem box13231_6_gram38_right_eq : splitChild? row13231Orientation.signs box13231_6_gram22_right 0 0 4 7 (-89930292986378) true = box13231_6_gram38_right := by decide +kernel

private def box13231_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram38_left.bind (run row13231Orientation.signs 8 0xb9a4a974b041a9b754b7b1a77584ba74))).map Grid.toRows)
private def box13231_6_gram39_run0 : Option (Grid 12) := box13231_6_gram39_run0Rows.map Grid.ofRows
private theorem box13231_6_gram39_run0_eq : (box13231_6_gram38_left.bind (run row13231Orientation.signs 8 0xb9a4a974b041a9b754b7b1a77584ba74)) = box13231_6_gram39_run0 := by decide +kernel

private theorem box13231_6_gram39_run : box13231_6_gram38_left.bind (run row13231Orientation.signs 8 0xb9a4a974b041a9b754b7b1a77584ba74) = box13231_6_gram39_run0 :=
  box13231_6_gram39_run0_eq

private def box13231_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram39_run0 0 0 3 4 (89815473589112) false).map Grid.toRows)
private def box13231_6_gram39_left : Option (Grid 12) := box13231_6_gram39_leftRows.map Grid.ofRows
private theorem box13231_6_gram39_left_eq : splitChild? row13231Orientation.signs box13231_6_gram39_run0 0 0 3 4 (89815473589112) false = box13231_6_gram39_left := by decide +kernel

private def box13231_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram39_run0 0 0 3 4 (89815473589112) true).map Grid.toRows)
private def box13231_6_gram39_right : Option (Grid 12) := box13231_6_gram39_rightRows.map Grid.ofRows
private theorem box13231_6_gram39_right_eq : splitChild? row13231Orientation.signs box13231_6_gram39_run0 0 0 3 4 (89815473589112) true = box13231_6_gram39_right := by decide +kernel

private def box13231_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram39_left.bind (run row13231Orientation.signs 9 0x708380437230421054b38473b04370434031))).map Grid.toRows)
private def box13231_6_gram40_run0 : Option (Grid 12) := box13231_6_gram40_run0Rows.map Grid.ofRows
private theorem box13231_6_gram40_run0_eq : (box13231_6_gram39_left.bind (run row13231Orientation.signs 9 0x708380437230421054b38473b04370434031)) = box13231_6_gram40_run0 := by decide +kernel

private theorem box13231_6_gram40_run : box13231_6_gram39_left.bind (run row13231Orientation.signs 9 0x708380437230421054b38473b04370434031) = box13231_6_gram40_run0 :=
  box13231_6_gram40_run0_eq

private def box13231_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram40_run0 0 0 4 7 (-101574657136445) false).map Grid.toRows)
private def box13231_6_gram40_left : Option (Grid 12) := box13231_6_gram40_leftRows.map Grid.ofRows
private theorem box13231_6_gram40_left_eq : splitChild? row13231Orientation.signs box13231_6_gram40_run0 0 0 4 7 (-101574657136445) false = box13231_6_gram40_left := by decide +kernel

private def box13231_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram40_run0 0 0 4 7 (-101574657136445) true).map Grid.toRows)
private def box13231_6_gram40_right : Option (Grid 12) := box13231_6_gram40_rightRows.map Grid.ofRows
private theorem box13231_6_gram40_right_eq : splitChild? row13231Orientation.signs box13231_6_gram40_run0 0 0 4 7 (-101574657136445) true = box13231_6_gram40_right := by decide +kernel

private def box13231_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram40_left.bind (run row13231Orientation.signs 32 0x973272a17291927197217240324042302130432072b942b932b992a6a2b3b2533240b285425382a0324042b992a670838043b840a230a296a3b4a1b4a0b4b9a4ba74a974917484737043))).map Grid.toRows)
private def box13231_6_gram41_run0 : Option (Grid 12) := box13231_6_gram41_run0Rows.map Grid.ofRows
private theorem box13231_6_gram41_run0_eq : (box13231_6_gram40_left.bind (run row13231Orientation.signs 32 0x973272a17291927197217240324042302130432072b942b932b992a6a2b3b2533240b285425382a0324042b992a670838043b840a230a296a3b4a1b4a0b4b9a4ba74a974917484737043)) = box13231_6_gram41_run0 := by decide +kernel

private def box13231_6_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram41_run0.bind (run row13231Orientation.signs 5 0x973272a1729192719721))).map Grid.toRows)
private def box13231_6_gram41_run32 : Option (Grid 12) := box13231_6_gram41_run32Rows.map Grid.ofRows
private theorem box13231_6_gram41_run32_eq : (box13231_6_gram41_run0.bind (run row13231Orientation.signs 5 0x973272a1729192719721)) = box13231_6_gram41_run32 := by decide +kernel

private theorem box13231_6_gram41_run : box13231_6_gram40_left.bind (run row13231Orientation.signs 37 0x973272a17291927197217240324042302130432072b942b932b992a6a2b3b2533240b285425382a0324042b992a670838043b840a230a296a3b4a1b4a0b4b9a4ba74a974917484737043) = box13231_6_gram41_run32 :=
  run_from_eq row13231Orientation.signs 32 5 0x973272a17291927197217240324042302130432072b942b932b992a6a2b3b2533240b285425382a0324042b992a670838043b840a230a296a3b4a1b4a0b4b9a4ba74a974917484737043 box13231_6_gram41_run0_eq (box13231_6_gram41_run32_eq)

def box13231_6_gram41 : Tree 12 := .close 37 0x973272a17291927197217240324042302130432072b942b932b992a6a2b3b2533240b285425382a0324042b992a670838043b840a230a296a3b4a1b4a0b4b9a4ba74a974917484737043
private theorem box13231_6_gram41_checked : box13231_6_gram41.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram40_left = true :=
  Tree.checkToFrom_close_eq box13231_6_gram41_run (by decide +kernel)

private def box13231_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram40_right.bind (run row13231Orientation.signs 32 0xa29692a4a2b3b2534253324042a6a296b285b8534253927182a072a03240421042a6a29654b392712130804372a032a0a296a3b4a0b4ba74a974b374a3749174b074847371437043))).map Grid.toRows)
private def box13231_6_gram42_run0 : Option (Grid 12) := box13231_6_gram42_run0Rows.map Grid.ofRows
private theorem box13231_6_gram42_run0_eq : (box13231_6_gram40_right.bind (run row13231Orientation.signs 32 0xa29692a4a2b3b2534253324042a6a296b285b8534253927182a072a03240421042a6a29654b392712130804372a032a0a296a3b4a0b4ba74a974b374a3749174b074847371437043)) = box13231_6_gram42_run0 := by decide +kernel

private def box13231_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram42_run0.bind (run row13231Orientation.signs 4 0xa29692a4a2b3b253))).map Grid.toRows)
private def box13231_6_gram42_run32 : Option (Grid 12) := box13231_6_gram42_run32Rows.map Grid.ofRows
private theorem box13231_6_gram42_run32_eq : (box13231_6_gram42_run0.bind (run row13231Orientation.signs 4 0xa29692a4a2b3b253)) = box13231_6_gram42_run32 := by decide +kernel

private theorem box13231_6_gram42_run : box13231_6_gram40_right.bind (run row13231Orientation.signs 36 0xa29692a4a2b3b2534253324042a6a296b285b8534253927182a072a03240421042a6a29654b392712130804372a032a0a296a3b4a0b4ba74a974b374a3749174b074847371437043) = box13231_6_gram42_run32 :=
  run_from_eq row13231Orientation.signs 32 4 0xa29692a4a2b3b2534253324042a6a296b285b8534253927182a072a03240421042a6a29654b392712130804372a032a0a296a3b4a0b4ba74a974b374a3749174b074847371437043 box13231_6_gram42_run0_eq (box13231_6_gram42_run32_eq)

def box13231_6_gram42 : Tree 12 := .close 36 0xa29692a4a2b3b2534253324042a6a296b285b8534253927182a072a03240421042a6a29654b392712130804372a032a0a296a3b4a0b4ba74a974b374a3749174b074847371437043
private theorem box13231_6_gram42_checked : box13231_6_gram42.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box13231_6_gram42_run (by decide +kernel)

def box13231_6_gram40 : Tree 12 := .split 9 0x708380437230421054b38473b04370434031 4 7 (-101574657136445) box13231_6_gram41 box13231_6_gram42
private theorem box13231_6_gram40_checked : box13231_6_gram40.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram39_left = true :=
  Tree.checkToFrom_split_eq box13231_6_gram40_run box13231_6_gram40_left_eq box13231_6_gram40_right_eq box13231_6_gram41_checked box13231_6_gram42_checked

private def box13231_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram39_right.bind (run row13231Orientation.signs 32 0xb092b052b29092a6a29442b3b253b243b04390435043934242314031b29032402130431092a6429654b3b0439043423140313240a2304310421092a6a0b4a37490747083b0438043704390414031a2304310a0b4a374937442b38473b0434031))).map Grid.toRows)
private def box13231_6_gram43_run0 : Option (Grid 12) := box13231_6_gram43_run0Rows.map Grid.ofRows
private theorem box13231_6_gram43_run0_eq : (box13231_6_gram39_right.bind (run row13231Orientation.signs 32 0xb092b052b29092a6a29442b3b253b243b04390435043934242314031b29032402130431092a6429654b3b0439043423140313240a2304310421092a6a0b4a37490747083b0438043704390414031a2304310a0b4a374937442b38473b0434031)) = box13231_6_gram43_run0 := by decide +kernel

private def box13231_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram43_run0.bind (run row13231Orientation.signs 16 0xb092b052b29092a6a29442b3b253b243b04390435043934242314031b2903240))).map Grid.toRows)
private def box13231_6_gram43_run32 : Option (Grid 12) := box13231_6_gram43_run32Rows.map Grid.ofRows
private theorem box13231_6_gram43_run32_eq : (box13231_6_gram43_run0.bind (run row13231Orientation.signs 16 0xb092b052b29092a6a29442b3b253b243b04390435043934242314031b2903240)) = box13231_6_gram43_run32 := by decide +kernel

private theorem box13231_6_gram43_run : box13231_6_gram39_right.bind (run row13231Orientation.signs 48 0xb092b052b29092a6a29442b3b253b243b04390435043934242314031b29032402130431092a6429654b3b0439043423140313240a2304310421092a6a0b4a37490747083b0438043704390414031a2304310a0b4a374937442b38473b0434031) = box13231_6_gram43_run32 :=
  run_from_eq row13231Orientation.signs 32 16 0xb092b052b29092a6a29442b3b253b243b04390435043934242314031b29032402130431092a6429654b3b0439043423140313240a2304310421092a6a0b4a37490747083b0438043704390414031a2304310a0b4a374937442b38473b0434031 box13231_6_gram43_run0_eq (box13231_6_gram43_run32_eq)

def box13231_6_gram43 : Tree 12 := .close 48 0xb092b052b29092a6a29442b3b253b243b04390435043934242314031b29032402130431092a6429654b3b0439043423140313240a2304310421092a6a0b4a37490747083b0438043704390414031a2304310a0b4a374937442b38473b0434031
private theorem box13231_6_gram43_checked : box13231_6_gram43.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box13231_6_gram43_run (by decide +kernel)

def box13231_6_gram39 : Tree 12 := .split 8 0xb9a4a974b041a9b754b7b1a77584ba74 3 4 (89815473589112) box13231_6_gram40 box13231_6_gram43
private theorem box13231_6_gram39_checked : box13231_6_gram39.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box13231_6_gram39_run box13231_6_gram39_left_eq box13231_6_gram39_right_eq box13231_6_gram40_checked box13231_6_gram43_checked

private def box13231_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram38_right.bind (run row13231Orientation.signs 6 0xb9a4a974b041a9b7b1a7ba74))).map Grid.toRows)
private def box13231_6_gram44_run0 : Option (Grid 12) := box13231_6_gram44_run0Rows.map Grid.ofRows
private theorem box13231_6_gram44_run0_eq : (box13231_6_gram38_right.bind (run row13231Orientation.signs 6 0xb9a4a974b041a9b7b1a7ba74)) = box13231_6_gram44_run0 := by decide +kernel

private theorem box13231_6_gram44_run : box13231_6_gram38_right.bind (run row13231Orientation.signs 6 0xb9a4a974b041a9b7b1a7ba74) = box13231_6_gram44_run0 :=
  box13231_6_gram44_run0_eq

private def box13231_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram44_run0 0 0 3 4 (89815473589112) false).map Grid.toRows)
private def box13231_6_gram44_left : Option (Grid 12) := box13231_6_gram44_leftRows.map Grid.ofRows
private theorem box13231_6_gram44_left_eq : splitChild? row13231Orientation.signs box13231_6_gram44_run0 0 0 3 4 (89815473589112) false = box13231_6_gram44_left := by decide +kernel

private def box13231_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram44_run0 0 0 3 4 (89815473589112) true).map Grid.toRows)
private def box13231_6_gram44_right : Option (Grid 12) := box13231_6_gram44_rightRows.map Grid.ofRows
private theorem box13231_6_gram44_right_eq : splitChild? row13231Orientation.signs box13231_6_gram44_run0 0 0 3 4 (89815473589112) true = box13231_6_gram44_right := by decide +kernel

private def box13231_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram44_left.bind (run row13231Orientation.signs 10 0x72304210a3b4a0b4b07454b35483847370434031))).map Grid.toRows)
private def box13231_6_gram45_run0 : Option (Grid 12) := box13231_6_gram45_run0Rows.map Grid.ofRows
private theorem box13231_6_gram45_run0_eq : (box13231_6_gram44_left.bind (run row13231Orientation.signs 10 0x72304210a3b4a0b4b07454b35483847370434031)) = box13231_6_gram45_run0 := by decide +kernel

private theorem box13231_6_gram45_run : box13231_6_gram44_left.bind (run row13231Orientation.signs 10 0x72304210a3b4a0b4b07454b35483847370434031) = box13231_6_gram45_run0 :=
  box13231_6_gram45_run0_eq

private def box13231_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram45_run0 0 0 4 7 (-78285928836312) false).map Grid.toRows)
private def box13231_6_gram45_left : Option (Grid 12) := box13231_6_gram45_leftRows.map Grid.ofRows
private theorem box13231_6_gram45_left_eq : splitChild? row13231Orientation.signs box13231_6_gram45_run0 0 0 4 7 (-78285928836312) false = box13231_6_gram45_left := by decide +kernel

private def box13231_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram45_run0 0 0 4 7 (-78285928836312) true).map Grid.toRows)
private def box13231_6_gram45_right : Option (Grid 12) := box13231_6_gram45_rightRows.map Grid.ofRows
private theorem box13231_6_gram45_right_eq : splitChild? row13231Orientation.signs box13231_6_gram45_run0 0 0 4 7 (-78285928836312) true = box13231_6_gram45_right := by decide +kernel

private def box13231_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram45_left.bind (run row13231Orientation.signs 28 0xa352a5323240a5b742a6a29692a442537543324042a6a29654b3927172a0723064a9a296a0b4ba74a974b374a3749174b074a07471437043))).map Grid.toRows)
private def box13231_6_gram46_run0 : Option (Grid 12) := box13231_6_gram46_run0Rows.map Grid.ofRows
private theorem box13231_6_gram46_run0_eq : (box13231_6_gram45_left.bind (run row13231Orientation.signs 28 0xa352a5323240a5b742a6a29692a442537543324042a6a29654b3927172a0723064a9a296a0b4ba74a974b374a3749174b074a07471437043)) = box13231_6_gram46_run0 := by decide +kernel

private theorem box13231_6_gram46_run : box13231_6_gram45_left.bind (run row13231Orientation.signs 28 0xa352a5323240a5b742a6a29692a442537543324042a6a29654b3927172a0723064a9a296a0b4ba74a974b374a3749174b074a07471437043) = box13231_6_gram46_run0 :=
  box13231_6_gram46_run0_eq

def box13231_6_gram46 : Tree 12 := .close 28 0xa352a5323240a5b742a6a29692a442537543324042a6a29654b3927172a0723064a9a296a0b4ba74a974b374a3749174b074a07471437043
private theorem box13231_6_gram46_checked : box13231_6_gram46.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box13231_6_gram46_run (by decide +kernel)

private def box13231_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram45_right.bind (run row13231Orientation.signs 32 0x5420429792a642a6728592a4a25342537543504372a182a03240213042a6a29654b38043927172a032a064a9a5b7b3a7a296a1b4a0b4ba74a974a374b1749174b074a074754371437043))).map Grid.toRows)
private def box13231_6_gram47_run0 : Option (Grid 12) := box13231_6_gram47_run0Rows.map Grid.ofRows
private theorem box13231_6_gram47_run0_eq : (box13231_6_gram45_right.bind (run row13231Orientation.signs 32 0x5420429792a642a6728592a4a25342537543504372a182a03240213042a6a29654b38043927172a032a064a9a5b7b3a7a296a1b4a0b4ba74a974a374b1749174b074a074754371437043)) = box13231_6_gram47_run0 := by decide +kernel

private def box13231_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram47_run0.bind (run row13231Orientation.signs 5 0x5420429792a642a67285))).map Grid.toRows)
private def box13231_6_gram47_run32 : Option (Grid 12) := box13231_6_gram47_run32Rows.map Grid.ofRows
private theorem box13231_6_gram47_run32_eq : (box13231_6_gram47_run0.bind (run row13231Orientation.signs 5 0x5420429792a642a67285)) = box13231_6_gram47_run32 := by decide +kernel

private theorem box13231_6_gram47_run : box13231_6_gram45_right.bind (run row13231Orientation.signs 37 0x5420429792a642a6728592a4a25342537543504372a182a03240213042a6a29654b38043927172a032a064a9a5b7b3a7a296a1b4a0b4ba74a974a374b1749174b074a074754371437043) = box13231_6_gram47_run32 :=
  run_from_eq row13231Orientation.signs 32 5 0x5420429792a642a6728592a4a25342537543504372a182a03240213042a6a29654b38043927172a032a064a9a5b7b3a7a296a1b4a0b4ba74a974a374b1749174b074a074754371437043 box13231_6_gram47_run0_eq (box13231_6_gram47_run32_eq)

def box13231_6_gram47 : Tree 12 := .close 37 0x5420429792a642a6728592a4a25342537543504372a182a03240213042a6a29654b38043927172a032a064a9a5b7b3a7a296a1b4a0b4ba74a974a374b1749174b074a074754371437043
private theorem box13231_6_gram47_checked : box13231_6_gram47.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box13231_6_gram47_run (by decide +kernel)

def box13231_6_gram45 : Tree 12 := .split 10 0x72304210a3b4a0b4b07454b35483847370434031 4 7 (-78285928836312) box13231_6_gram46 box13231_6_gram47
private theorem box13231_6_gram45_checked : box13231_6_gram45.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram44_left = true :=
  Tree.checkToFrom_split_eq box13231_6_gram45_run box13231_6_gram45_left_eq box13231_6_gram45_right_eq box13231_6_gram46_checked box13231_6_gram47_checked

private def box13231_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram44_right.bind (run row13231Orientation.signs 32 0xa962a271927172402130321072b921b992a642a6a296a1b4b253b24371439271423172a03240b140a230723021304310a296a0b4a374b1749174b0747143b0437043423140313240431042104031431042b34031))).map Grid.toRows)
private def box13231_6_gram48_run0 : Option (Grid 12) := box13231_6_gram48_run0Rows.map Grid.ofRows
private theorem box13231_6_gram48_run0_eq : (box13231_6_gram44_right.bind (run row13231Orientation.signs 32 0xa962a271927172402130321072b921b992a642a6a296a1b4b253b24371439271423172a03240b140a230723021304310a296a0b4a374b1749174b0747143b0437043423140313240431042104031431042b34031)) = box13231_6_gram48_run0 := by decide +kernel

private def box13231_6_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram48_run0.bind (run row13231Orientation.signs 10 0xa962a271927172402130321072b921b992a642a6))).map Grid.toRows)
private def box13231_6_gram48_run32 : Option (Grid 12) := box13231_6_gram48_run32Rows.map Grid.ofRows
private theorem box13231_6_gram48_run32_eq : (box13231_6_gram48_run0.bind (run row13231Orientation.signs 10 0xa962a271927172402130321072b921b992a642a6)) = box13231_6_gram48_run32 := by decide +kernel

private theorem box13231_6_gram48_run : box13231_6_gram44_right.bind (run row13231Orientation.signs 42 0xa962a271927172402130321072b921b992a642a6a296a1b4b253b24371439271423172a03240b140a230723021304310a296a0b4a374b1749174b0747143b0437043423140313240431042104031431042b34031) = box13231_6_gram48_run32 :=
  run_from_eq row13231Orientation.signs 32 10 0xa962a271927172402130321072b921b992a642a6a296a1b4b253b24371439271423172a03240b140a230723021304310a296a0b4a374b1749174b0747143b0437043423140313240431042104031431042b34031 box13231_6_gram48_run0_eq (box13231_6_gram48_run32_eq)

def box13231_6_gram48 : Tree 12 := .close 42 0xa962a271927172402130321072b921b992a642a6a296a1b4b253b24371439271423172a03240b140a230723021304310a296a0b4a374b1749174b0747143b0437043423140313240431042104031431042b34031
private theorem box13231_6_gram48_checked : box13231_6_gram48.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box13231_6_gram48_run (by decide +kernel)

def box13231_6_gram44 : Tree 12 := .split 6 0xb9a4a974b041a9b7b1a7ba74 3 4 (89815473589112) box13231_6_gram45 box13231_6_gram48
private theorem box13231_6_gram44_checked : box13231_6_gram44.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box13231_6_gram44_run box13231_6_gram44_left_eq box13231_6_gram44_right_eq box13231_6_gram45_checked box13231_6_gram48_checked

def box13231_6_gram38 : Tree 12 := .split 0 0x0 4 7 (-89930292986378) box13231_6_gram39 box13231_6_gram44
private theorem box13231_6_gram38_checked : box13231_6_gram38.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box13231_6_gram38_run box13231_6_gram38_left_eq box13231_6_gram38_right_eq box13231_6_gram39_checked box13231_6_gram44_checked

def box13231_6_gram22 : Tree 12 := .split 1 0x6497 3 4 (66565018421401) box13231_6_gram23 box13231_6_gram38
private theorem box13231_6_gram22_checked : box13231_6_gram22.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box13231_6_gram22_run box13231_6_gram22_left_eq box13231_6_gram22_right_eq box13231_6_gram23_checked box13231_6_gram38_checked

private def box13231_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram21_right.bind (run row13231Orientation.signs 27 0x64a97694a97474baba7474ba64a9ba74a97474baba7474baba7474ba6194ba74b174917474ba64a96497ba74a97474baa9b7b1a7ba74))).map Grid.toRows)
private def box13231_6_gram49_run0 : Option (Grid 12) := box13231_6_gram49_run0Rows.map Grid.ofRows
private theorem box13231_6_gram49_run0_eq : (box13231_6_gram21_right.bind (run row13231Orientation.signs 27 0x64a97694a97474baba7474ba64a9ba74a97474baba7474baba7474ba6194ba74b174917474ba64a96497ba74a97474baa9b7b1a7ba74)) = box13231_6_gram49_run0 := by decide +kernel

private theorem box13231_6_gram49_run : box13231_6_gram21_right.bind (run row13231Orientation.signs 27 0x64a97694a97474baba7474ba64a9ba74a97474baba7474baba7474ba6194ba74b174917474ba64a96497ba74a97474baa9b7b1a7ba74) = box13231_6_gram49_run0 :=
  box13231_6_gram49_run0_eq

private def box13231_6_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram49_run0 0 0 3 4 (66565018421401) false).map Grid.toRows)
private def box13231_6_gram49_left : Option (Grid 12) := box13231_6_gram49_leftRows.map Grid.ofRows
private theorem box13231_6_gram49_left_eq : splitChild? row13231Orientation.signs box13231_6_gram49_run0 0 0 3 4 (66565018421401) false = box13231_6_gram49_left := by decide +kernel

private def box13231_6_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram49_run0 0 0 3 4 (66565018421401) true).map Grid.toRows)
private def box13231_6_gram49_right : Option (Grid 12) := box13231_6_gram49_rightRows.map Grid.ofRows
private theorem box13231_6_gram49_right_eq : splitChild? row13231Orientation.signs box13231_6_gram49_run0 0 0 3 4 (66565018421401) true = box13231_6_gram49_right := by decide +kernel

private def box13231_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram49_left.bind (run row13231Orientation.signs 32 0x605265a16170613063b961a960a950a85198a8b7a5b790a6a09695a47694a9745174a07490746074507454b397437543814370434071903174ba64a95198a5b74397a1b4b6a495a476945384ba74a974b874a5745374b174917495b354b38473a073b853845397437543814370434031a5b7b3a74397b9a4a39463947584937454b39341))).map Grid.toRows)
private def box13231_6_gram50_run0 : Option (Grid 12) := box13231_6_gram50_run0Rows.map Grid.ofRows
private theorem box13231_6_gram50_run0_eq : (box13231_6_gram49_left.bind (run row13231Orientation.signs 32 0x605265a16170613063b961a960a950a85198a8b7a5b790a6a09695a47694a9745174a07490746074507454b397437543814370434071903174ba64a95198a5b74397a1b4b6a495a476945384ba74a974b874a5745374b174917495b354b38473a073b853845397437543814370434031a5b7b3a74397b9a4a39463947584937454b39341)) = box13231_6_gram50_run0 := by decide +kernel

private def box13231_6_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram50_run0.bind (run row13231Orientation.signs 32 0x605265a16170613063b961a960a950a85198a8b7a5b790a6a09695a47694a9745174a07490746074507454b397437543814370434071903174ba64a95198a5b74397a1b4))).map Grid.toRows)
private def box13231_6_gram50_run32 : Option (Grid 12) := box13231_6_gram50_run32Rows.map Grid.ofRows
private theorem box13231_6_gram50_run32_eq : (box13231_6_gram50_run0.bind (run row13231Orientation.signs 32 0x605265a16170613063b961a960a950a85198a8b7a5b790a6a09695a47694a9745174a07490746074507454b397437543814370434071903174ba64a95198a5b74397a1b4)) = box13231_6_gram50_run32 := by decide +kernel

private def box13231_6_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram50_run32.bind (run row13231Orientation.signs 2 0x605265a1))).map Grid.toRows)
private def box13231_6_gram50_run64 : Option (Grid 12) := box13231_6_gram50_run64Rows.map Grid.ofRows
private theorem box13231_6_gram50_run64_eq : (box13231_6_gram50_run32.bind (run row13231Orientation.signs 2 0x605265a1)) = box13231_6_gram50_run64 := by decide +kernel

private theorem box13231_6_gram50_run : box13231_6_gram49_left.bind (run row13231Orientation.signs 66 0x605265a16170613063b961a960a950a85198a8b7a5b790a6a09695a47694a9745174a07490746074507454b397437543814370434071903174ba64a95198a5b74397a1b4b6a495a476945384ba74a974b874a5745374b174917495b354b38473a073b853845397437543814370434031a5b7b3a74397b9a4a39463947584937454b39341) = box13231_6_gram50_run64 :=
  run_from_eq row13231Orientation.signs 32 34 0x605265a16170613063b961a960a950a85198a8b7a5b790a6a09695a47694a9745174a07490746074507454b397437543814370434071903174ba64a95198a5b74397a1b4b6a495a476945384ba74a974b874a5745374b174917495b354b38473a073b853845397437543814370434031a5b7b3a74397b9a4a39463947584937454b39341 box13231_6_gram50_run0_eq (run_from_eq row13231Orientation.signs 32 2 0x605265a16170613063b961a960a950a85198a8b7a5b790a6a09695a47694a9745174a07490746074507454b397437543814370434071903174ba64a95198a5b74397a1b4 box13231_6_gram50_run32_eq (box13231_6_gram50_run64_eq))

def box13231_6_gram50 : Tree 12 := .close 66 0x605265a16170613063b961a960a950a85198a8b7a5b790a6a09695a47694a9745174a07490746074507454b397437543814370434071903174ba64a95198a5b74397a1b4b6a495a476945384ba74a974b874a5745374b174917495b354b38473a073b853845397437543814370434031a5b7b3a74397b9a4a39463947584937454b39341
private theorem box13231_6_gram50_checked : box13231_6_gram50.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram49_left = true :=
  Tree.checkToFrom_close_eq box13231_6_gram50_run (by decide +kernel)

private def box13231_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram49_right.bind (run row13231Orientation.signs 32 0x72917261762172a0a230723061302130632063b960b9b6a961a990a6a29632b5a0947094a97432a0b290934074ba60b9b6a992a690a6a296a3b4a1b4a0b4b9a4b6a47694ba74b374a374b1749174b074a0749074607470439341b041a04190414031))).map Grid.toRows)
private def box13231_6_gram51_run0 : Option (Grid 12) := box13231_6_gram51_run0Rows.map Grid.ofRows
private theorem box13231_6_gram51_run0_eq : (box13231_6_gram49_right.bind (run row13231Orientation.signs 32 0x72917261762172a0a230723061302130632063b960b9b6a961a990a6a29632b5a0947094a97432a0b290934074ba60b9b6a992a690a6a296a3b4a1b4a0b4b9a4b6a47694ba74b374a374b1749174b074a0749074607470439341b041a04190414031)) = box13231_6_gram51_run0 := by decide +kernel

private def box13231_6_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram51_run0.bind (run row13231Orientation.signs 17 0x72917261762172a0a230723061302130632063b960b9b6a961a990a6a29632b5a094))).map Grid.toRows)
private def box13231_6_gram51_run32 : Option (Grid 12) := box13231_6_gram51_run32Rows.map Grid.ofRows
private theorem box13231_6_gram51_run32_eq : (box13231_6_gram51_run0.bind (run row13231Orientation.signs 17 0x72917261762172a0a230723061302130632063b960b9b6a961a990a6a29632b5a094)) = box13231_6_gram51_run32 := by decide +kernel

private theorem box13231_6_gram51_run : box13231_6_gram49_right.bind (run row13231Orientation.signs 49 0x72917261762172a0a230723061302130632063b960b9b6a961a990a6a29632b5a0947094a97432a0b290934074ba60b9b6a992a690a6a296a3b4a1b4a0b4b9a4b6a47694ba74b374a374b1749174b074a0749074607470439341b041a04190414031) = box13231_6_gram51_run32 :=
  run_from_eq row13231Orientation.signs 32 17 0x72917261762172a0a230723061302130632063b960b9b6a961a990a6a29632b5a0947094a97432a0b290934074ba60b9b6a992a690a6a296a3b4a1b4a0b4b9a4b6a47694ba74b374a374b1749174b074a0749074607470439341b041a04190414031 box13231_6_gram51_run0_eq (box13231_6_gram51_run32_eq)

def box13231_6_gram51 : Tree 12 := .close 49 0x72917261762172a0a230723061302130632063b960b9b6a961a990a6a29632b5a0947094a97432a0b290934074ba60b9b6a992a690a6a296a3b4a1b4a0b4b9a4b6a47694ba74b374a374b1749174b074a0749074607470439341b041a04190414031
private theorem box13231_6_gram51_checked : box13231_6_gram51.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram49_right = true :=
  Tree.checkToFrom_close_eq box13231_6_gram51_run (by decide +kernel)

def box13231_6_gram49 : Tree 12 := .split 27 0x64a97694a97474baba7474ba64a9ba74a97474baba7474baba7474ba6194ba74b174917474ba64a96497ba74a97474baa9b7b1a7ba74 3 4 (66565018421401) box13231_6_gram50 box13231_6_gram51
private theorem box13231_6_gram49_checked : box13231_6_gram49.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box13231_6_gram49_run box13231_6_gram49_left_eq box13231_6_gram49_right_eq box13231_6_gram50_checked box13231_6_gram51_checked

def box13231_6_gram21 : Tree 12 := .split 0 0x0 4 7 (-66641564686245) box13231_6_gram22 box13231_6_gram49
private theorem box13231_6_gram21_checked : box13231_6_gram21.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box13231_6_gram21_run box13231_6_gram21_left_eq box13231_6_gram21_right_eq box13231_6_gram22_checked box13231_6_gram49_checked

private def box13231_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_gram20_right.bind (run row13231Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13231_6_gram52_run0 : Option (Grid 12) := box13231_6_gram52_run0Rows.map Grid.ofRows
private theorem box13231_6_gram52_run0_eq : (box13231_6_gram20_right.bind (run row13231Orientation.signs 1 0x3041)) = box13231_6_gram52_run0 := by decide +kernel

private theorem box13231_6_gram52_run : box13231_6_gram20_right.bind (run row13231Orientation.signs 1 0x3041) = box13231_6_gram52_run0 :=
  box13231_6_gram52_run0_eq

def box13231_6_gram52 : Tree 12 := .close 1 0x3041
private theorem box13231_6_gram52_checked : box13231_6_gram52.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box13231_6_gram52_run (by decide +kernel)

def box13231_6_gram20 : Tree 12 := .split 0 0x0 3 4 (113065928756824) box13231_6_gram21 box13231_6_gram52
theorem box13231_6_gram20_checked : box13231_6_gram20.checkToFrom row13231Orientation.signs (fun _ => false) box13231_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box13231_6_gram20_run box13231_6_gram20_left_eq box13231_6_gram20_right_eq box13231_6_gram21_checked box13231_6_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
