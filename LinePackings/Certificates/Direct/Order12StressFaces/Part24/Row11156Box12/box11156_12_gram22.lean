module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box12.Bounds

/-! # Gram checks for row 11156 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11156_12_gram22_run : box11156_12_gram21_left.bind (run row11156Orientation.signs 0 0x0) = box11156_12_gram21_left :=
  run_from_zero row11156Orientation.signs 0 box11156_12_gram21_left

private def box11156_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram21_left 0 0 3 4 (46096731560641) false).map Grid.toRows)
private def box11156_12_gram22_left : Option (Grid 12) := box11156_12_gram22_leftRows.map Grid.ofRows
private theorem box11156_12_gram22_left_eq : splitChild? row11156Orientation.signs box11156_12_gram21_left 0 0 3 4 (46096731560641) false = box11156_12_gram22_left := by decide +kernel

private def box11156_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram21_left 0 0 3 4 (46096731560641) true).map Grid.toRows)
private def box11156_12_gram22_right : Option (Grid 12) := box11156_12_gram22_rightRows.map Grid.ofRows
private theorem box11156_12_gram22_right_eq : splitChild? row11156Orientation.signs box11156_12_gram21_left 0 0 3 4 (46096731560641) true = box11156_12_gram22_right := by decide +kernel

private def box11156_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram22_left.bind (run row11156Orientation.signs 5 0xa0989043903193644031))).map Grid.toRows)
private def box11156_12_gram23_run0 : Option (Grid 12) := box11156_12_gram23_run0Rows.map Grid.ofRows
private theorem box11156_12_gram23_run0_eq : (box11156_12_gram22_left.bind (run row11156Orientation.signs 5 0xa0989043903193644031)) = box11156_12_gram23_run0 := by decide +kernel

private theorem box11156_12_gram23_run : box11156_12_gram22_left.bind (run row11156Orientation.signs 5 0xa0989043903193644031) = box11156_12_gram23_run0 :=
  box11156_12_gram23_run0_eq

private def box11156_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram23_run0 0 0 3 6 (80426676105429) false).map Grid.toRows)
private def box11156_12_gram23_left : Option (Grid 12) := box11156_12_gram23_leftRows.map Grid.ofRows
private theorem box11156_12_gram23_left_eq : splitChild? row11156Orientation.signs box11156_12_gram23_run0 0 0 3 6 (80426676105429) false = box11156_12_gram23_left := by decide +kernel

private def box11156_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram23_run0 0 0 3 6 (80426676105429) true).map Grid.toRows)
private def box11156_12_gram23_right : Option (Grid 12) := box11156_12_gram23_rightRows.map Grid.ofRows
private theorem box11156_12_gram23_right_eq : splitChild? row11156Orientation.signs box11156_12_gram23_run0 0 0 3 6 (80426676105429) true = box11156_12_gram23_right := by decide +kernel

private def box11156_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram23_left.bind (run row11156Orientation.signs 12 0x6031a3406194a084849370639143b4a59364546360436031))).map Grid.toRows)
private def box11156_12_gram24_run0 : Option (Grid 12) := box11156_12_gram24_run0Rows.map Grid.ofRows
private theorem box11156_12_gram24_run0_eq : (box11156_12_gram23_left.bind (run row11156Orientation.signs 12 0x6031a3406194a084849370639143b4a59364546360436031)) = box11156_12_gram24_run0 := by decide +kernel

private theorem box11156_12_gram24_run : box11156_12_gram23_left.bind (run row11156Orientation.signs 12 0x6031a3406194a084849370639143b4a59364546360436031) = box11156_12_gram24_run0 :=
  box11156_12_gram24_run0_eq

private def box11156_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram24_run0 0 0 3 4 (36342446522549) false).map Grid.toRows)
private def box11156_12_gram24_left : Option (Grid 12) := box11156_12_gram24_leftRows.map Grid.ofRows
private theorem box11156_12_gram24_left_eq : splitChild? row11156Orientation.signs box11156_12_gram24_run0 0 0 3 4 (36342446522549) false = box11156_12_gram24_left := by decide +kernel

private def box11156_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram24_run0 0 0 3 4 (36342446522549) true).map Grid.toRows)
private def box11156_12_gram24_right : Option (Grid 12) := box11156_12_gram24_rightRows.map Grid.ofRows
private theorem box11156_12_gram24_right_eq : splitChild? row11156Orientation.signs box11156_12_gram24_run0 0 0 3 4 (36342446522549) true = box11156_12_gram24_right := by decide +kernel

private def box11156_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram24_left.bind (run row11156Orientation.signs 32 0xb172b14272b17261213032b6b1a6b4a5b2a5b3a4a254b483b1837183b873b67387638163a243b342b632a36154ba86a9b4a6b4a5b2a542a5b3a4a164a254b673a943a6438643a243b3428761a361326054ba86a9b4a6b6a4a164849381934263a64360313260a398a394936471638143614360434031))).map Grid.toRows)
private def box11156_12_gram25_run0 : Option (Grid 12) := box11156_12_gram25_run0Rows.map Grid.ofRows
private theorem box11156_12_gram25_run0_eq : (box11156_12_gram24_left.bind (run row11156Orientation.signs 32 0xb172b14272b17261213032b6b1a6b4a5b2a5b3a4a254b483b1837183b873b67387638163a243b342b632a36154ba86a9b4a6b4a5b2a542a5b3a4a164a254b673a943a6438643a243b3428761a361326054ba86a9b4a6b6a4a164849381934263a64360313260a398a394936471638143614360434031)) = box11156_12_gram25_run0 := by decide +kernel

private def box11156_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram25_run0.bind (run row11156Orientation.signs 27 0xb172b14272b17261213032b6b1a6b4a5b2a5b3a4a254b483b1837183b873b67387638163a243b342b632a36154ba86a9b4a6b4a5b2a5))).map Grid.toRows)
private def box11156_12_gram25_run32 : Option (Grid 12) := box11156_12_gram25_run32Rows.map Grid.ofRows
private theorem box11156_12_gram25_run32_eq : (box11156_12_gram25_run0.bind (run row11156Orientation.signs 27 0xb172b14272b17261213032b6b1a6b4a5b2a5b3a4a254b483b1837183b873b67387638163a243b342b632a36154ba86a9b4a6b4a5b2a5)) = box11156_12_gram25_run32 := by decide +kernel

private theorem box11156_12_gram25_run : box11156_12_gram24_left.bind (run row11156Orientation.signs 59 0xb172b14272b17261213032b6b1a6b4a5b2a5b3a4a254b483b1837183b873b67387638163a243b342b632a36154ba86a9b4a6b4a5b2a542a5b3a4a164a254b673a943a6438643a243b3428761a361326054ba86a9b4a6b6a4a164849381934263a64360313260a398a394936471638143614360434031) = box11156_12_gram25_run32 :=
  run_from_eq row11156Orientation.signs 32 27 0xb172b14272b17261213032b6b1a6b4a5b2a5b3a4a254b483b1837183b873b67387638163a243b342b632a36154ba86a9b4a6b4a5b2a542a5b3a4a164a254b673a943a6438643a243b3428761a361326054ba86a9b4a6b6a4a164849381934263a64360313260a398a394936471638143614360434031 box11156_12_gram25_run0_eq (box11156_12_gram25_run32_eq)

def box11156_12_gram25 : Tree 12 := .close 59 0xb172b14272b17261213032b6b1a6b4a5b2a5b3a4a254b483b1837183b873b67387638163a243b342b632a36154ba86a9b4a6b4a5b2a542a5b3a4a164a254b673a943a6438643a243b3428761a361326054ba86a9b4a6b6a4a164849381934263a64360313260a398a394936471638143614360434031
private theorem box11156_12_gram25_checked : box11156_12_gram25.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box11156_12_gram25_run (by decide +kernel)

private def box11156_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram24_right.bind (run row11156Orientation.signs 18 0x74b2b472b4323240b2a542a5b3a4a2637263a243a3413240a140a3989364746340317430))).map Grid.toRows)
private def box11156_12_gram26_run0 : Option (Grid 12) := box11156_12_gram26_run0Rows.map Grid.ofRows
private theorem box11156_12_gram26_run0_eq : (box11156_12_gram24_right.bind (run row11156Orientation.signs 18 0x74b2b472b4323240b2a542a5b3a4a2637263a243a3413240a140a3989364746340317430)) = box11156_12_gram26_run0 := by decide +kernel

private theorem box11156_12_gram26_run : box11156_12_gram24_right.bind (run row11156Orientation.signs 18 0x74b2b472b4323240b2a542a5b3a4a2637263a243a3413240a140a3989364746340317430) = box11156_12_gram26_run0 :=
  box11156_12_gram26_run0_eq

def box11156_12_gram26 : Tree 12 := .close 18 0x74b2b472b4323240b2a542a5b3a4a2637263a243a3413240a140a3989364746340317430
private theorem box11156_12_gram26_checked : box11156_12_gram26.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram26_run (by decide +kernel)

def box11156_12_gram24 : Tree 12 := .split 12 0x6031a3406194a084849370639143b4a59364546360436031 3 4 (36342446522549) box11156_12_gram25 box11156_12_gram26
private theorem box11156_12_gram24_checked : box11156_12_gram24.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram24_run box11156_12_gram24_left_eq box11156_12_gram24_right_eq box11156_12_gram25_checked box11156_12_gram26_checked

private def box11156_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram23_right.bind (run row11156Orientation.signs 4 0xb4a5936454637163))).map Grid.toRows)
private def box11156_12_gram27_run0 : Option (Grid 12) := box11156_12_gram27_run0Rows.map Grid.ofRows
private theorem box11156_12_gram27_run0_eq : (box11156_12_gram23_right.bind (run row11156Orientation.signs 4 0xb4a5936454637163)) = box11156_12_gram27_run0 := by decide +kernel

private theorem box11156_12_gram27_run : box11156_12_gram23_right.bind (run row11156Orientation.signs 4 0xb4a5936454637163) = box11156_12_gram27_run0 :=
  box11156_12_gram27_run0_eq

private def box11156_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram27_run0 0 0 3 4 (36342446522549) false).map Grid.toRows)
private def box11156_12_gram27_left : Option (Grid 12) := box11156_12_gram27_leftRows.map Grid.ofRows
private theorem box11156_12_gram27_left_eq : splitChild? row11156Orientation.signs box11156_12_gram27_run0 0 0 3 4 (36342446522549) false = box11156_12_gram27_left := by decide +kernel

private def box11156_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram27_run0 0 0 3 4 (36342446522549) true).map Grid.toRows)
private def box11156_12_gram27_right : Option (Grid 12) := box11156_12_gram27_rightRows.map Grid.ofRows
private theorem box11156_12_gram27_right_eq : splitChild? row11156Orientation.signs box11156_12_gram27_run0 0 0 3 4 (36342446522549) true = box11156_12_gram27_right := by decide +kernel

private def box11156_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram27_left.bind (run row11156Orientation.signs 32 0x54bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a4a16454bab4a6b4a5b6a4a643a36154bab4a6b4a5b6a4a164a643a36154bab4a554bab4a6b6a4a164a643a361a643a14390316031a398619491439043a340a084a67493648493746365436043a34174314031))).map Grid.toRows)
private def box11156_12_gram28_run0 : Option (Grid 12) := box11156_12_gram28_run0Rows.map Grid.ofRows
private theorem box11156_12_gram28_run0_eq : (box11156_12_gram27_left.bind (run row11156Orientation.signs 32 0x54bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a4a16454bab4a6b4a5b6a4a643a36154bab4a6b4a5b6a4a164a643a36154bab4a554bab4a6b6a4a164a643a361a643a14390316031a398619491439043a340a084a67493648493746365436043a34174314031)) = box11156_12_gram28_run0 := by decide +kernel

private def box11156_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram28_run0.bind (run row11156Orientation.signs 29 0x54bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a4a16454bab4a6b4a5b6a4a643a36154bab4a6))).map Grid.toRows)
private def box11156_12_gram28_run32 : Option (Grid 12) := box11156_12_gram28_run32Rows.map Grid.ofRows
private theorem box11156_12_gram28_run32_eq : (box11156_12_gram28_run0.bind (run row11156Orientation.signs 29 0x54bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a4a16454bab4a6b4a5b6a4a643a36154bab4a6)) = box11156_12_gram28_run32 := by decide +kernel

private theorem box11156_12_gram28_run : box11156_12_gram27_left.bind (run row11156Orientation.signs 61 0x54bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a4a16454bab4a6b4a5b6a4a643a36154bab4a6b4a5b6a4a164a643a36154bab4a554bab4a6b6a4a164a643a361a643a14390316031a398619491439043a340a084a67493648493746365436043a34174314031) = box11156_12_gram28_run32 :=
  run_from_eq row11156Orientation.signs 32 29 0x54bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a4a16454bab4a6b4a5b6a4a643a36154bab4a6b4a5b6a4a164a643a36154bab4a554bab4a6b6a4a164a643a361a643a14390316031a398619491439043a340a084a67493648493746365436043a34174314031 box11156_12_gram28_run0_eq (box11156_12_gram28_run32_eq)

private def box11156_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram28_run32 0 0 3 6 (85810527567526) false).map Grid.toRows)
private def box11156_12_gram28_left : Option (Grid 12) := box11156_12_gram28_leftRows.map Grid.ofRows
private theorem box11156_12_gram28_left_eq : splitChild? row11156Orientation.signs box11156_12_gram28_run32 0 0 3 6 (85810527567526) false = box11156_12_gram28_left := by decide +kernel

private def box11156_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram28_run32 0 0 3 6 (85810527567526) true).map Grid.toRows)
private def box11156_12_gram28_right : Option (Grid 12) := box11156_12_gram28_rightRows.map Grid.ofRows
private theorem box11156_12_gram28_right_eq : splitChild? row11156Orientation.signs box11156_12_gram28_run32 0 0 3 6 (85810527567526) true = box11156_12_gram28_right := by decide +kernel

private def box11156_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram28_left.bind (run row11156Orientation.signs 32 0x1063605360b2506265215170213065ba32b6b2a5b68575a4b3a451a450a45384a164a254b483b873b673a76387637063a643a243a04360b25062b342a3616521217065ba54ba86a9b4a5b2a5b485b3a451a4a164a254b873b673b073876372634263a6438643a2435143b342a361326054bab4a65386b4a5b2a5b3a45384a164a2548493b67342637063a643a243b342a3615361726160318790326054ba86a9a398b4a6b4a551a4b67497649364a164746342637063a64361436043a36160313260))).map Grid.toRows)
private def box11156_12_gram29_run0 : Option (Grid 12) := box11156_12_gram29_run0Rows.map Grid.ofRows
private theorem box11156_12_gram29_run0_eq : (box11156_12_gram28_left.bind (run row11156Orientation.signs 32 0x1063605360b2506265215170213065ba32b6b2a5b68575a4b3a451a450a45384a164a254b483b873b673a76387637063a643a243a04360b25062b342a3616521217065ba54ba86a9b4a5b2a5b485b3a451a4a164a254b873b673b073876372634263a6438643a2435143b342a361326054bab4a65386b4a5b2a5b3a45384a164a2548493b67342637063a643a243b342a3615361726160318790326054ba86a9a398b4a6b4a551a4b67497649364a164746342637063a64361436043a36160313260)) = box11156_12_gram29_run0 := by decide +kernel

private def box11156_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram29_run0.bind (run row11156Orientation.signs 32 0x1063605360b2506265215170213065ba32b6b2a5b68575a4b3a451a450a45384a164a254b483b873b673a76387637063a643a243a04360b25062b342a3616521217065ba54ba86a9b4a5b2a5b485b3a451a4a164a254b873b673b073876372634263a6438643a2435143b342a361326054bab4a65386b4a5b2a5b3a45384a164a254))).map Grid.toRows)
private def box11156_12_gram29_run32 : Option (Grid 12) := box11156_12_gram29_run32Rows.map Grid.ofRows
private theorem box11156_12_gram29_run32_eq : (box11156_12_gram29_run0.bind (run row11156Orientation.signs 32 0x1063605360b2506265215170213065ba32b6b2a5b68575a4b3a451a450a45384a164a254b483b873b673a76387637063a643a243a04360b25062b342a3616521217065ba54ba86a9b4a5b2a5b485b3a451a4a164a254b873b673b073876372634263a6438643a2435143b342a361326054bab4a65386b4a5b2a5b3a45384a164a254)) = box11156_12_gram29_run32 := by decide +kernel

private def box11156_12_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram29_run32.bind (run row11156Orientation.signs 32 0x1063605360b2506265215170213065ba32b6b2a5b68575a4b3a451a450a45384a164a254b483b873b673a76387637063a643a243a04360b25062b342a36165212170))).map Grid.toRows)
private def box11156_12_gram29_run64 : Option (Grid 12) := box11156_12_gram29_run64Rows.map Grid.ofRows
private theorem box11156_12_gram29_run64_eq : (box11156_12_gram29_run32.bind (run row11156Orientation.signs 32 0x1063605360b2506265215170213065ba32b6b2a5b68575a4b3a451a450a45384a164a254b483b873b673a76387637063a643a243a04360b25062b342a36165212170)) = box11156_12_gram29_run64 := by decide +kernel

private def box11156_12_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram29_run64.bind (run row11156Orientation.signs 1 0x1063))).map Grid.toRows)
private def box11156_12_gram29_run96 : Option (Grid 12) := box11156_12_gram29_run96Rows.map Grid.ofRows
private theorem box11156_12_gram29_run96_eq : (box11156_12_gram29_run64.bind (run row11156Orientation.signs 1 0x1063)) = box11156_12_gram29_run96 := by decide +kernel

private theorem box11156_12_gram29_run : box11156_12_gram28_left.bind (run row11156Orientation.signs 97 0x1063605360b2506265215170213065ba32b6b2a5b68575a4b3a451a450a45384a164a254b483b873b673a76387637063a643a243a04360b25062b342a3616521217065ba54ba86a9b4a5b2a5b485b3a451a4a164a254b873b673b073876372634263a6438643a2435143b342a361326054bab4a65386b4a5b2a5b3a45384a164a2548493b67342637063a643a243b342a3615361726160318790326054ba86a9a398b4a6b4a551a4b67497649364a164746342637063a64361436043a36160313260) = box11156_12_gram29_run96 :=
  run_from_eq row11156Orientation.signs 32 65 0x1063605360b2506265215170213065ba32b6b2a5b68575a4b3a451a450a45384a164a254b483b873b673a76387637063a643a243a04360b25062b342a3616521217065ba54ba86a9b4a5b2a5b485b3a451a4a164a254b873b673b073876372634263a6438643a2435143b342a361326054bab4a65386b4a5b2a5b3a45384a164a2548493b67342637063a643a243b342a3615361726160318790326054ba86a9a398b4a6b4a551a4b67497649364a164746342637063a64361436043a36160313260 box11156_12_gram29_run0_eq (run_from_eq row11156Orientation.signs 32 33 0x1063605360b2506265215170213065ba32b6b2a5b68575a4b3a451a450a45384a164a254b483b873b673a76387637063a643a243a04360b25062b342a3616521217065ba54ba86a9b4a5b2a5b485b3a451a4a164a254b873b673b073876372634263a6438643a2435143b342a361326054bab4a65386b4a5b2a5b3a45384a164a254 box11156_12_gram29_run32_eq (run_from_eq row11156Orientation.signs 32 1 0x1063605360b2506265215170213065ba32b6b2a5b68575a4b3a451a450a45384a164a254b483b873b673a76387637063a643a243a04360b25062b342a36165212170 box11156_12_gram29_run64_eq (box11156_12_gram29_run96_eq)))

def box11156_12_gram29 : Tree 12 := .close 97 0x1063605360b2506265215170213065ba32b6b2a5b68575a4b3a451a450a45384a164a254b483b873b673a76387637063a643a243a04360b25062b342a3616521217065ba54ba86a9b4a5b2a5b485b3a451a4a164a254b873b673b073876372634263a6438643a2435143b342a361326054bab4a65386b4a5b2a5b3a45384a164a2548493b67342637063a643a243b342a3615361726160318790326054ba86a9a398b4a6b4a551a4b67497649364a164746342637063a64361436043a36160313260
private theorem box11156_12_gram29_checked : box11156_12_gram29.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box11156_12_gram29_run (by decide +kernel)

private def box11156_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram28_right.bind (run row11156Orientation.signs 32 0x54bab4a6b4a5b2a55384a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6a296b4a57263a6439243326054bab4a5b6748493a361536172616031879054bab4a651a4b6749764936474637063a64361436043))).map Grid.toRows)
private def box11156_12_gram30_run0 : Option (Grid 12) := box11156_12_gram30_run0Rows.map Grid.ofRows
private theorem box11156_12_gram30_run0_eq : (box11156_12_gram28_right.bind (run row11156Orientation.signs 32 0x54bab4a6b4a5b2a55384a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6a296b4a57263a6439243326054bab4a5b6748493a361536172616031879054bab4a651a4b6749764936474637063a64361436043)) = box11156_12_gram30_run0 := by decide +kernel

private def box11156_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram30_run0.bind (run row11156Orientation.signs 32 0x54bab4a6b4a5b2a55384a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5))).map Grid.toRows)
private def box11156_12_gram30_run32 : Option (Grid 12) := box11156_12_gram30_run32Rows.map Grid.ofRows
private theorem box11156_12_gram30_run32_eq : (box11156_12_gram30_run0.bind (run row11156Orientation.signs 32 0x54bab4a6b4a5b2a55384a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5)) = box11156_12_gram30_run32 := by decide +kernel

private def box11156_12_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram30_run32.bind (run row11156Orientation.signs 28 0x54bab4a6b4a5b2a55384a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673))).map Grid.toRows)
private def box11156_12_gram30_run64 : Option (Grid 12) := box11156_12_gram30_run64Rows.map Grid.ofRows
private theorem box11156_12_gram30_run64_eq : (box11156_12_gram30_run32.bind (run row11156Orientation.signs 28 0x54bab4a6b4a5b2a55384a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673)) = box11156_12_gram30_run64 := by decide +kernel

private theorem box11156_12_gram30_run : box11156_12_gram28_right.bind (run row11156Orientation.signs 92 0x54bab4a6b4a5b2a55384a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6a296b4a57263a6439243326054bab4a5b6748493a361536172616031879054bab4a651a4b6749764936474637063a64361436043) = box11156_12_gram30_run64 :=
  run_from_eq row11156Orientation.signs 32 60 0x54bab4a6b4a5b2a55384a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6a296b4a57263a6439243326054bab4a5b6748493a361536172616031879054bab4a651a4b6749764936474637063a64361436043 box11156_12_gram30_run0_eq (run_from_eq row11156Orientation.signs 32 28 0x54bab4a6b4a5b2a55384a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5 box11156_12_gram30_run32_eq (box11156_12_gram30_run64_eq))

private def box11156_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram30_run64 0 0 3 4 (31465304003503) false).map Grid.toRows)
private def box11156_12_gram30_left : Option (Grid 12) := box11156_12_gram30_leftRows.map Grid.ofRows
private theorem box11156_12_gram30_left_eq : splitChild? row11156Orientation.signs box11156_12_gram30_run64 0 0 3 4 (31465304003503) false = box11156_12_gram30_left := by decide +kernel

private def box11156_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram30_run64 0 0 3 4 (31465304003503) true).map Grid.toRows)
private def box11156_12_gram30_right : Option (Grid 12) := box11156_12_gram30_rightRows.map Grid.ofRows
private theorem box11156_12_gram30_right_eq : splitChild? row11156Orientation.signs box11156_12_gram30_run64 0 0 3 4 (31465304003503) true = box11156_12_gram30_right := by decide +kernel

private def box11156_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram30_left.bind (run row11156Orientation.signs 32 0x32b732b6b376b2a5b685a254b873b6738763726342638643a243b342a3617261652121703260324065ba54baa398b4a6b4a5b2a5b3a451a4a3849364a164a2548493b67342637063a643a243614351436043b3424031))).map Grid.toRows)
private def box11156_12_gram31_run0 : Option (Grid 12) := box11156_12_gram31_run0Rows.map Grid.ofRows
private theorem box11156_12_gram31_run0_eq : (box11156_12_gram30_left.bind (run row11156Orientation.signs 32 0x32b732b6b376b2a5b685a254b873b6738763726342638643a243b342a3617261652121703260324065ba54baa398b4a6b4a5b2a5b3a451a4a3849364a164a2548493b67342637063a643a243614351436043b3424031)) = box11156_12_gram31_run0 := by decide +kernel

private def box11156_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram31_run0.bind (run row11156Orientation.signs 11 0x32b732b6b376b2a5b685a254b873b673876372634263))).map Grid.toRows)
private def box11156_12_gram31_run32 : Option (Grid 12) := box11156_12_gram31_run32Rows.map Grid.ofRows
private theorem box11156_12_gram31_run32_eq : (box11156_12_gram31_run0.bind (run row11156Orientation.signs 11 0x32b732b6b376b2a5b685a254b873b673876372634263)) = box11156_12_gram31_run32 := by decide +kernel

private theorem box11156_12_gram31_run : box11156_12_gram30_left.bind (run row11156Orientation.signs 43 0x32b732b6b376b2a5b685a254b873b6738763726342638643a243b342a3617261652121703260324065ba54baa398b4a6b4a5b2a5b3a451a4a3849364a164a2548493b67342637063a643a243614351436043b3424031) = box11156_12_gram31_run32 :=
  run_from_eq row11156Orientation.signs 32 11 0x32b732b6b376b2a5b685a254b873b6738763726342638643a243b342a3617261652121703260324065ba54baa398b4a6b4a5b2a5b3a451a4a3849364a164a2548493b67342637063a643a243614351436043b3424031 box11156_12_gram31_run0_eq (box11156_12_gram31_run32_eq)

def box11156_12_gram31 : Tree 12 := .close 43 0x32b732b6b376b2a5b685a254b873b6738763726342638643a243b342a3617261652121703260324065ba54baa398b4a6b4a5b2a5b3a451a4a3849364a164a2548493b67342637063a643a243614351436043b3424031
private theorem box11156_12_gram31_checked : box11156_12_gram31.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box11156_12_gram31_run (by decide +kernel)

private def box11156_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram30_right.bind (run row11156Orientation.signs 21 0x32b6b376b2a5a254b6734263a243b342b632324054bab4a6b2a5b3a4a384a2548493a643a243a3414031))).map Grid.toRows)
private def box11156_12_gram32_run0 : Option (Grid 12) := box11156_12_gram32_run0Rows.map Grid.ofRows
private theorem box11156_12_gram32_run0_eq : (box11156_12_gram30_right.bind (run row11156Orientation.signs 21 0x32b6b376b2a5a254b6734263a243b342b632324054bab4a6b2a5b3a4a384a2548493a643a243a3414031)) = box11156_12_gram32_run0 := by decide +kernel

private theorem box11156_12_gram32_run : box11156_12_gram30_right.bind (run row11156Orientation.signs 21 0x32b6b376b2a5a254b6734263a243b342b632324054bab4a6b2a5b3a4a384a2548493a643a243a3414031) = box11156_12_gram32_run0 :=
  box11156_12_gram32_run0_eq

def box11156_12_gram32 : Tree 12 := .close 21 0x32b6b376b2a5a254b6734263a243b342b632324054bab4a6b2a5b3a4a384a2548493a643a243a3414031
private theorem box11156_12_gram32_checked : box11156_12_gram32.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram32_run (by decide +kernel)

def box11156_12_gram30 : Tree 12 := .split 92 0x54bab4a6b4a5b2a55384a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6b4a5b2a5a254b673b34254bab4a6a296b4a57263a6439243326054bab4a5b6748493a361536172616031879054bab4a651a4b6749764936474637063a64361436043 3 4 (31465304003503) box11156_12_gram31 box11156_12_gram32
private theorem box11156_12_gram30_checked : box11156_12_gram30.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box11156_12_gram30_run box11156_12_gram30_left_eq box11156_12_gram30_right_eq box11156_12_gram31_checked box11156_12_gram32_checked

def box11156_12_gram28 : Tree 12 := .split 61 0x54bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a454bab4a6b4a5b6a4a16454bab4a6b4a5b6a4a643a36154bab4a6b4a5b6a4a164a643a36154bab4a554bab4a6b6a4a164a643a361a643a14390316031a398619491439043a340a084a67493648493746365436043a34174314031 3 6 (85810527567526) box11156_12_gram29 box11156_12_gram30
private theorem box11156_12_gram28_checked : box11156_12_gram28.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram28_run box11156_12_gram28_left_eq box11156_12_gram28_right_eq box11156_12_gram29_checked box11156_12_gram30_checked

private def box11156_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram27_right.bind (run row11156Orientation.signs 18 0x42b7b4a5b2a5a254a243a34154baa398746372634263b432a34032407430706360434031))).map Grid.toRows)
private def box11156_12_gram33_run0 : Option (Grid 12) := box11156_12_gram33_run0Rows.map Grid.ofRows
private theorem box11156_12_gram33_run0_eq : (box11156_12_gram27_right.bind (run row11156Orientation.signs 18 0x42b7b4a5b2a5a254a243a34154baa398746372634263b432a34032407430706360434031)) = box11156_12_gram33_run0 := by decide +kernel

private theorem box11156_12_gram33_run : box11156_12_gram27_right.bind (run row11156Orientation.signs 18 0x42b7b4a5b2a5a254a243a34154baa398746372634263b432a34032407430706360434031) = box11156_12_gram33_run0 :=
  box11156_12_gram33_run0_eq

def box11156_12_gram33 : Tree 12 := .close 18 0x42b7b4a5b2a5a254a243a34154baa398746372634263b432a34032407430706360434031
private theorem box11156_12_gram33_checked : box11156_12_gram33.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram33_run (by decide +kernel)

def box11156_12_gram27 : Tree 12 := .split 4 0xb4a5936454637163 3 4 (36342446522549) box11156_12_gram28 box11156_12_gram33
private theorem box11156_12_gram27_checked : box11156_12_gram27.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box11156_12_gram27_run box11156_12_gram27_left_eq box11156_12_gram27_right_eq box11156_12_gram28_checked box11156_12_gram33_checked

def box11156_12_gram23 : Tree 12 := .split 5 0xa0989043903193644031 3 6 (80426676105429) box11156_12_gram24 box11156_12_gram27
private theorem box11156_12_gram23_checked : box11156_12_gram23.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram23_run box11156_12_gram23_left_eq box11156_12_gram23_right_eq box11156_12_gram24_checked box11156_12_gram27_checked

private def box11156_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram22_right.bind (run row11156Orientation.signs 16 0xb4a59243b34254bab4a54263804354ba8493b4323240b4a59364546360434031))).map Grid.toRows)
private def box11156_12_gram34_run0 : Option (Grid 12) := box11156_12_gram34_run0Rows.map Grid.ofRows
private theorem box11156_12_gram34_run0_eq : (box11156_12_gram22_right.bind (run row11156Orientation.signs 16 0xb4a59243b34254bab4a54263804354ba8493b4323240b4a59364546360434031)) = box11156_12_gram34_run0 := by decide +kernel

private theorem box11156_12_gram34_run : box11156_12_gram22_right.bind (run row11156Orientation.signs 16 0xb4a59243b34254bab4a54263804354ba8493b4323240b4a59364546360434031) = box11156_12_gram34_run0 :=
  box11156_12_gram34_run0_eq

private def box11156_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram34_run0 0 0 3 6 (80426676105429) false).map Grid.toRows)
private def box11156_12_gram34_left : Option (Grid 12) := box11156_12_gram34_leftRows.map Grid.ofRows
private theorem box11156_12_gram34_left_eq : splitChild? row11156Orientation.signs box11156_12_gram34_run0 0 0 3 6 (80426676105429) false = box11156_12_gram34_left := by decide +kernel

private def box11156_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram34_run0 0 0 3 6 (80426676105429) true).map Grid.toRows)
private def box11156_12_gram34_right : Option (Grid 12) := box11156_12_gram34_rightRows.map Grid.ofRows
private theorem box11156_12_gram34_right_eq : splitChild? row11156Orientation.signs box11156_12_gram34_run0 0 0 3 6 (80426676105429) true = box11156_12_gram34_right := by decide +kernel

private def box11156_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram34_left.bind (run row11156Orientation.signs 25 0x6321213032b7b2a5a254a243b342a341a14054baa398b4a5a34054bab4a5a084849372634263324054baa098936490626031))).map Grid.toRows)
private def box11156_12_gram35_run0 : Option (Grid 12) := box11156_12_gram35_run0Rows.map Grid.ofRows
private theorem box11156_12_gram35_run0_eq : (box11156_12_gram34_left.bind (run row11156Orientation.signs 25 0x6321213032b7b2a5a254a243b342a341a14054baa398b4a5a34054bab4a5a084849372634263324054baa098936490626031)) = box11156_12_gram35_run0 := by decide +kernel

private theorem box11156_12_gram35_run : box11156_12_gram34_left.bind (run row11156Orientation.signs 25 0x6321213032b7b2a5a254a243b342a341a14054baa398b4a5a34054bab4a5a084849372634263324054baa098936490626031) = box11156_12_gram35_run0 :=
  box11156_12_gram35_run0_eq

def box11156_12_gram35 : Tree 12 := .close 25 0x6321213032b7b2a5a254a243b342a341a14054baa398b4a5a34054bab4a5a084849372634263324054baa098936490626031
private theorem box11156_12_gram35_checked : box11156_12_gram35.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box11156_12_gram35_run (by decide +kernel)

private def box11156_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram34_right.bind (run row11156Orientation.signs 10 0xb372b34232b7b376b673b27372634263b342b632))).map Grid.toRows)
private def box11156_12_gram36_run0 : Option (Grid 12) := box11156_12_gram36_run0Rows.map Grid.ofRows
private theorem box11156_12_gram36_run0_eq : (box11156_12_gram34_right.bind (run row11156Orientation.signs 10 0xb372b34232b7b376b673b27372634263b342b632)) = box11156_12_gram36_run0 := by decide +kernel

private theorem box11156_12_gram36_run : box11156_12_gram34_right.bind (run row11156Orientation.signs 10 0xb372b34232b7b376b673b27372634263b342b632) = box11156_12_gram36_run0 :=
  box11156_12_gram36_run0_eq

def box11156_12_gram36 : Tree 12 := .close 10 0xb372b34232b7b376b673b27372634263b342b632
private theorem box11156_12_gram36_checked : box11156_12_gram36.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box11156_12_gram36_run (by decide +kernel)

def box11156_12_gram34 : Tree 12 := .split 16 0xb4a59243b34254bab4a54263804354ba8493b4323240b4a59364546360434031 3 6 (80426676105429) box11156_12_gram35 box11156_12_gram36
private theorem box11156_12_gram34_checked : box11156_12_gram34.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box11156_12_gram34_run box11156_12_gram34_left_eq box11156_12_gram34_right_eq box11156_12_gram35_checked box11156_12_gram36_checked

def box11156_12_gram22 : Tree 12 := .split 0 0x0 3 4 (46096731560641) box11156_12_gram23 box11156_12_gram34
theorem box11156_12_gram22_checked : box11156_12_gram22.checkToFrom row11156Orientation.signs (fun _ => false) box11156_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box11156_12_gram22_run box11156_12_gram22_left_eq box11156_12_gram22_right_eq box11156_12_gram23_checked box11156_12_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
