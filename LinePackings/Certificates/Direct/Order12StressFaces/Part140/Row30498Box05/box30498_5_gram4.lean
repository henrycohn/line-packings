module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box05.Bounds

/-! # Gram checks for row 30498 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram3_left.bind (run row30498Orientation.signs 1 0xa082))).map Grid.toRows)
private def box30498_5_gram4_run0 : Option (Grid 12) := box30498_5_gram4_run0Rows.map Grid.ofRows
private theorem box30498_5_gram4_run0_eq : (box30498_5_gram3_left.bind (run row30498Orientation.signs 1 0xa082)) = box30498_5_gram4_run0 := by decide +kernel

private theorem box30498_5_gram4_run : box30498_5_gram3_left.bind (run row30498Orientation.signs 1 0xa082) = box30498_5_gram4_run0 :=
  box30498_5_gram4_run0_eq

private def box30498_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram4_run0 0 0 5 10 (59833064686868) false).map Grid.toRows)
private def box30498_5_gram4_left : Option (Grid 12) := box30498_5_gram4_leftRows.map Grid.ofRows
private theorem box30498_5_gram4_left_eq : splitChild? row30498Orientation.signs box30498_5_gram4_run0 0 0 5 10 (59833064686868) false = box30498_5_gram4_left := by decide +kernel

private def box30498_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram4_run0 0 0 5 10 (59833064686868) true).map Grid.toRows)
private def box30498_5_gram4_right : Option (Grid 12) := box30498_5_gram4_rightRows.map Grid.ofRows
private theorem box30498_5_gram4_right_eq : splitChild? row30498Orientation.signs box30498_5_gram4_run0 0 0 5 10 (59833064686868) true = box30498_5_gram4_right := by decide +kernel

private theorem box30498_5_gram5_run : box30498_5_gram4_left.bind (run row30498Orientation.signs 0 0x0) = box30498_5_gram4_left :=
  run_from_zero row30498Orientation.signs 0 box30498_5_gram4_left

private def box30498_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram4_left 0 0 2 10 (-89116408366095) false).map Grid.toRows)
private def box30498_5_gram5_left : Option (Grid 12) := box30498_5_gram5_leftRows.map Grid.ofRows
private theorem box30498_5_gram5_left_eq : splitChild? row30498Orientation.signs box30498_5_gram4_left 0 0 2 10 (-89116408366095) false = box30498_5_gram5_left := by decide +kernel

private def box30498_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram4_left 0 0 2 10 (-89116408366095) true).map Grid.toRows)
private def box30498_5_gram5_right : Option (Grid 12) := box30498_5_gram5_rightRows.map Grid.ofRows
private theorem box30498_5_gram5_right_eq : splitChild? row30498Orientation.signs box30498_5_gram4_left 0 0 2 10 (-89116408366095) true = box30498_5_gram5_right := by decide +kernel

private def box30498_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram5_left.bind (run row30498Orientation.signs 10 0x756265a265a070a250a2a07270a676a2a082a072))).map Grid.toRows)
private def box30498_5_gram6_run0 : Option (Grid 12) := box30498_5_gram6_run0Rows.map Grid.ofRows
private theorem box30498_5_gram6_run0_eq : (box30498_5_gram5_left.bind (run row30498Orientation.signs 10 0x756265a265a070a250a2a07270a676a2a082a072)) = box30498_5_gram6_run0 := by decide +kernel

private theorem box30498_5_gram6_run : box30498_5_gram5_left.bind (run row30498Orientation.signs 10 0x756265a265a070a250a2a07270a676a2a082a072) = box30498_5_gram6_run0 :=
  box30498_5_gram6_run0_eq

private def box30498_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram6_run0 0 0 5 10 (39408309462277) false).map Grid.toRows)
private def box30498_5_gram6_left : Option (Grid 12) := box30498_5_gram6_leftRows.map Grid.ofRows
private theorem box30498_5_gram6_left_eq : splitChild? row30498Orientation.signs box30498_5_gram6_run0 0 0 5 10 (39408309462277) false = box30498_5_gram6_left := by decide +kernel

private def box30498_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram6_run0 0 0 5 10 (39408309462277) true).map Grid.toRows)
private def box30498_5_gram6_right : Option (Grid 12) := box30498_5_gram6_rightRows.map Grid.ofRows
private theorem box30498_5_gram6_right_eq : splitChild? row30498Orientation.signs box30498_5_gram6_run0 0 0 5 10 (39408309462277) true = box30498_5_gram6_right := by decide +kernel

private def box30498_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram6_left.bind (run row30498Orientation.signs 20 0x74a5547174a571a59174a154547174a571a5a15454717120b762a152215050a8b7a5b2a5b26565a2))).map Grid.toRows)
private def box30498_5_gram7_run0 : Option (Grid 12) := box30498_5_gram7_run0Rows.map Grid.ofRows
private theorem box30498_5_gram7_run0_eq : (box30498_5_gram6_left.bind (run row30498Orientation.signs 20 0x74a5547174a571a59174a154547174a571a5a15454717120b762a152215050a8b7a5b2a5b26565a2)) = box30498_5_gram7_run0 := by decide +kernel

private theorem box30498_5_gram7_run : box30498_5_gram6_left.bind (run row30498Orientation.signs 20 0x74a5547174a571a59174a154547174a571a5a15454717120b762a152215050a8b7a5b2a5b26565a2) = box30498_5_gram7_run0 :=
  box30498_5_gram7_run0_eq

private def box30498_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram7_run0 0 0 2 10 (-100805217387497) false).map Grid.toRows)
private def box30498_5_gram7_left : Option (Grid 12) := box30498_5_gram7_leftRows.map Grid.ofRows
private theorem box30498_5_gram7_left_eq : splitChild? row30498Orientation.signs box30498_5_gram7_run0 0 0 2 10 (-100805217387497) false = box30498_5_gram7_left := by decide +kernel

private def box30498_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram7_run0 0 0 2 10 (-100805217387497) true).map Grid.toRows)
private def box30498_5_gram7_right : Option (Grid 12) := box30498_5_gram7_rightRows.map Grid.ofRows
private theorem box30498_5_gram7_right_eq : splitChild? row30498Orientation.signs box30498_5_gram7_run0 0 0 2 10 (-100805217387497) true = box30498_5_gram7_right := by decide +kernel

private def box30498_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram7_left.bind (run row30498Orientation.signs 9 0x65b995b796b59675b765957476a275a265a2))).map Grid.toRows)
private def box30498_5_gram8_run0 : Option (Grid 12) := box30498_5_gram8_run0Rows.map Grid.ofRows
private theorem box30498_5_gram8_run0_eq : (box30498_5_gram7_left.bind (run row30498Orientation.signs 9 0x65b995b796b59675b765957476a275a265a2)) = box30498_5_gram8_run0 := by decide +kernel

private theorem box30498_5_gram8_run : box30498_5_gram7_left.bind (run row30498Orientation.signs 9 0x65b995b796b59675b765957476a275a265a2) = box30498_5_gram8_run0 :=
  box30498_5_gram8_run0_eq

def box30498_5_gram8 : Tree 12 := .close 9 0x65b995b796b59675b765957476a275a265a2
private theorem box30498_5_gram8_checked : box30498_5_gram8.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box30498_5_gram8_run (by decide +kernel)

private def box30498_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram7_right.bind (run row30498Orientation.signs 12 0xb794b791b7417120b49774a5b475b76576a275a265a270a2))).map Grid.toRows)
private def box30498_5_gram9_run0 : Option (Grid 12) := box30498_5_gram9_run0Rows.map Grid.ofRows
private theorem box30498_5_gram9_run0_eq : (box30498_5_gram7_right.bind (run row30498Orientation.signs 12 0xb794b791b7417120b49774a5b475b76576a275a265a270a2)) = box30498_5_gram9_run0 := by decide +kernel

private theorem box30498_5_gram9_run : box30498_5_gram7_right.bind (run row30498Orientation.signs 12 0xb794b791b7417120b49774a5b475b76576a275a265a270a2) = box30498_5_gram9_run0 :=
  box30498_5_gram9_run0_eq

def box30498_5_gram9 : Tree 12 := .close 12 0xb794b791b7417120b49774a5b475b76576a275a265a270a2
private theorem box30498_5_gram9_checked : box30498_5_gram9.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box30498_5_gram9_run (by decide +kernel)

def box30498_5_gram7 : Tree 12 := .split 20 0x74a5547174a571a59174a154547174a571a5a15454717120b762a152215050a8b7a5b2a5b26565a2 2 10 (-100805217387497) box30498_5_gram8 box30498_5_gram9
private theorem box30498_5_gram7_checked : box30498_5_gram7.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box30498_5_gram7_run box30498_5_gram7_left_eq box30498_5_gram7_right_eq box30498_5_gram8_checked box30498_5_gram9_checked

private def box30498_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram6_right.bind (run row30498Orientation.signs 8 0xb7627562215050a8b7a5b2a565a250a2))).map Grid.toRows)
private def box30498_5_gram10_run0 : Option (Grid 12) := box30498_5_gram10_run0Rows.map Grid.ofRows
private theorem box30498_5_gram10_run0_eq : (box30498_5_gram6_right.bind (run row30498Orientation.signs 8 0xb7627562215050a8b7a5b2a565a250a2)) = box30498_5_gram10_run0 := by decide +kernel

private theorem box30498_5_gram10_run : box30498_5_gram6_right.bind (run row30498Orientation.signs 8 0xb7627562215050a8b7a5b2a565a250a2) = box30498_5_gram10_run0 :=
  box30498_5_gram10_run0_eq

private def box30498_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram10_run0 0 0 2 10 (-100805217387497) false).map Grid.toRows)
private def box30498_5_gram10_left : Option (Grid 12) := box30498_5_gram10_leftRows.map Grid.ofRows
private theorem box30498_5_gram10_left_eq : splitChild? row30498Orientation.signs box30498_5_gram10_run0 0 0 2 10 (-100805217387497) false = box30498_5_gram10_left := by decide +kernel

private def box30498_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram10_run0 0 0 2 10 (-100805217387497) true).map Grid.toRows)
private def box30498_5_gram10_right : Option (Grid 12) := box30498_5_gram10_rightRows.map Grid.ofRows
private theorem box30498_5_gram10_right_eq : splitChild? row30498Orientation.signs box30498_5_gram10_run0 0 0 2 10 (-100805217387497) true = box30498_5_gram10_right := by decide +kernel

private def box30498_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram10_left.bind (run row30498Orientation.signs 16 0x75417120549774a5756254712150712095b7b76576a265a270a250a2a08282a0))).map Grid.toRows)
private def box30498_5_gram11_run0 : Option (Grid 12) := box30498_5_gram11_run0Rows.map Grid.ofRows
private theorem box30498_5_gram11_run0_eq : (box30498_5_gram10_left.bind (run row30498Orientation.signs 16 0x75417120549774a5756254712150712095b7b76576a265a270a250a2a08282a0)) = box30498_5_gram11_run0 := by decide +kernel

private theorem box30498_5_gram11_run : box30498_5_gram10_left.bind (run row30498Orientation.signs 16 0x75417120549774a5756254712150712095b7b76576a265a270a250a2a08282a0) = box30498_5_gram11_run0 :=
  box30498_5_gram11_run0_eq

def box30498_5_gram11 : Tree 12 := .close 16 0x75417120549774a5756254712150712095b7b76576a265a270a250a2a08282a0
private theorem box30498_5_gram11_checked : box30498_5_gram11.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box30498_5_gram11_run (by decide +kernel)

private def box30498_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram10_right.bind (run row30498Orientation.signs 24 0xa195a975a17595a491a4a594a19471945471712095b7a9759175b7657562a1522150712095b7b76576a265a270a250a2))).map Grid.toRows)
private def box30498_5_gram12_run0 : Option (Grid 12) := box30498_5_gram12_run0Rows.map Grid.ofRows
private theorem box30498_5_gram12_run0_eq : (box30498_5_gram10_right.bind (run row30498Orientation.signs 24 0xa195a975a17595a491a4a594a19471945471712095b7a9759175b7657562a1522150712095b7b76576a265a270a250a2)) = box30498_5_gram12_run0 := by decide +kernel

private theorem box30498_5_gram12_run : box30498_5_gram10_right.bind (run row30498Orientation.signs 24 0xa195a975a17595a491a4a594a19471945471712095b7a9759175b7657562a1522150712095b7b76576a265a270a250a2) = box30498_5_gram12_run0 :=
  box30498_5_gram12_run0_eq

def box30498_5_gram12 : Tree 12 := .close 24 0xa195a975a17595a491a4a594a19471945471712095b7a9759175b7657562a1522150712095b7b76576a265a270a250a2
private theorem box30498_5_gram12_checked : box30498_5_gram12.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box30498_5_gram12_run (by decide +kernel)

def box30498_5_gram10 : Tree 12 := .split 8 0xb7627562215050a8b7a5b2a565a250a2 2 10 (-100805217387497) box30498_5_gram11 box30498_5_gram12
private theorem box30498_5_gram10_checked : box30498_5_gram10.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box30498_5_gram10_run box30498_5_gram10_left_eq box30498_5_gram10_right_eq box30498_5_gram11_checked box30498_5_gram12_checked

def box30498_5_gram6 : Tree 12 := .split 10 0x756265a265a070a250a2a07270a676a2a082a072 5 10 (39408309462277) box30498_5_gram7 box30498_5_gram10
private theorem box30498_5_gram6_checked : box30498_5_gram6.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box30498_5_gram6_run box30498_5_gram6_left_eq box30498_5_gram6_right_eq box30498_5_gram7_checked box30498_5_gram10_checked

private def box30498_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram5_right.bind (run row30498Orientation.signs 6 0xa152215065a776a250a2a062))).map Grid.toRows)
private def box30498_5_gram13_run0 : Option (Grid 12) := box30498_5_gram13_run0Rows.map Grid.ofRows
private theorem box30498_5_gram13_run0_eq : (box30498_5_gram5_right.bind (run row30498Orientation.signs 6 0xa152215065a776a250a2a062)) = box30498_5_gram13_run0 := by decide +kernel

private theorem box30498_5_gram13_run : box30498_5_gram5_right.bind (run row30498Orientation.signs 6 0xa152215065a776a250a2a062) = box30498_5_gram13_run0 :=
  box30498_5_gram13_run0_eq

private def box30498_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram13_run0 0 0 5 10 (39408309462277) false).map Grid.toRows)
private def box30498_5_gram13_left : Option (Grid 12) := box30498_5_gram13_leftRows.map Grid.ofRows
private theorem box30498_5_gram13_left_eq : splitChild? row30498Orientation.signs box30498_5_gram13_run0 0 0 5 10 (39408309462277) false = box30498_5_gram13_left := by decide +kernel

private def box30498_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram13_run0 0 0 5 10 (39408309462277) true).map Grid.toRows)
private def box30498_5_gram13_right : Option (Grid 12) := box30498_5_gram13_rightRows.map Grid.ofRows
private theorem box30498_5_gram13_right_eq : splitChild? row30498Orientation.signs box30498_5_gram13_run0 0 0 5 10 (39408309462277) true = box30498_5_gram13_right := by decide +kernel

private def box30498_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram13_left.bind (run row30498Orientation.signs 26 0x74a542a571a521a540a5a15461525471421074a521a540a5a1545471712070a250a2a082a07282a521a570a5a15465a250a254a1))).map Grid.toRows)
private def box30498_5_gram14_run0 : Option (Grid 12) := box30498_5_gram14_run0Rows.map Grid.ofRows
private theorem box30498_5_gram14_run0_eq : (box30498_5_gram13_left.bind (run row30498Orientation.signs 26 0x74a542a571a521a540a5a15461525471421074a521a540a5a1545471712070a250a2a082a07282a521a570a5a15465a250a254a1)) = box30498_5_gram14_run0 := by decide +kernel

private theorem box30498_5_gram14_run : box30498_5_gram13_left.bind (run row30498Orientation.signs 26 0x74a542a571a521a540a5a15461525471421074a521a540a5a1545471712070a250a2a082a07282a521a570a5a15465a250a254a1) = box30498_5_gram14_run0 :=
  box30498_5_gram14_run0_eq

private def box30498_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram14_run0 0 0 2 10 (-77427599344694) false).map Grid.toRows)
private def box30498_5_gram14_left : Option (Grid 12) := box30498_5_gram14_leftRows.map Grid.ofRows
private theorem box30498_5_gram14_left_eq : splitChild? row30498Orientation.signs box30498_5_gram14_run0 0 0 2 10 (-77427599344694) false = box30498_5_gram14_left := by decide +kernel

private def box30498_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram14_run0 0 0 2 10 (-77427599344694) true).map Grid.toRows)
private def box30498_5_gram14_right : Option (Grid 12) := box30498_5_gram14_rightRows.map Grid.ofRows
private theorem box30498_5_gram14_right_eq : splitChild? row30498Orientation.signs box30498_5_gram14_run0 0 0 2 10 (-77427599344694) true = box30498_5_gram14_right := by decide +kernel

private def box30498_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram14_left.bind (run row30498Orientation.signs 30 0xb975b7949574b7545471b741712095b7b49774a521a5b475b765a15470a2a082b76275625471b761712074a582a5b26576a275a265a270a2a0825471))).map Grid.toRows)
private def box30498_5_gram15_run0 : Option (Grid 12) := box30498_5_gram15_run0Rows.map Grid.ofRows
private theorem box30498_5_gram15_run0_eq : (box30498_5_gram14_left.bind (run row30498Orientation.signs 30 0xb975b7949574b7545471b741712095b7b49774a521a5b475b765a15470a2a082b76275625471b761712074a582a5b26576a275a265a270a2a0825471)) = box30498_5_gram15_run0 := by decide +kernel

private theorem box30498_5_gram15_run : box30498_5_gram14_left.bind (run row30498Orientation.signs 30 0xb975b7949574b7545471b741712095b7b49774a521a5b475b765a15470a2a082b76275625471b761712074a582a5b26576a275a265a270a2a0825471) = box30498_5_gram15_run0 :=
  box30498_5_gram15_run0_eq

def box30498_5_gram15 : Tree 12 := .close 30 0xb975b7949574b7545471b741712095b7b49774a521a5b475b765a15470a2a082b76275625471b761712074a582a5b26576a275a265a270a2a0825471
private theorem box30498_5_gram15_checked : box30498_5_gram15.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box30498_5_gram15_run (by decide +kernel)

private def box30498_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram14_right.bind (run row30498Orientation.signs 32 0xa15454a2a1524251a54154b7b49774a5b7945471b761712074a5b47570a2a082756261525471b7617120b7a674a582a521a5a15476a275a265a254a270a2ba52a1524210))).map Grid.toRows)
private def box30498_5_gram16_run0 : Option (Grid 12) := box30498_5_gram16_run0Rows.map Grid.ofRows
private theorem box30498_5_gram16_run0_eq : (box30498_5_gram14_right.bind (run row30498Orientation.signs 32 0xa15454a2a1524251a54154b7b49774a5b7945471b761712074a5b47570a2a082756261525471b7617120b7a674a582a521a5a15476a275a265a254a270a2ba52a1524210)) = box30498_5_gram16_run0 := by decide +kernel

private def box30498_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram16_run0.bind (run row30498Orientation.signs 2 0xa15454a2))).map Grid.toRows)
private def box30498_5_gram16_run32 : Option (Grid 12) := box30498_5_gram16_run32Rows.map Grid.ofRows
private theorem box30498_5_gram16_run32_eq : (box30498_5_gram16_run0.bind (run row30498Orientation.signs 2 0xa15454a2)) = box30498_5_gram16_run32 := by decide +kernel

private theorem box30498_5_gram16_run : box30498_5_gram14_right.bind (run row30498Orientation.signs 34 0xa15454a2a1524251a54154b7b49774a5b7945471b761712074a5b47570a2a082756261525471b7617120b7a674a582a521a5a15476a275a265a254a270a2ba52a1524210) = box30498_5_gram16_run32 :=
  run_from_eq row30498Orientation.signs 32 2 0xa15454a2a1524251a54154b7b49774a5b7945471b761712074a5b47570a2a082756261525471b7617120b7a674a582a521a5a15476a275a265a254a270a2ba52a1524210 box30498_5_gram16_run0_eq (box30498_5_gram16_run32_eq)

def box30498_5_gram16 : Tree 12 := .close 34 0xa15454a2a1524251a54154b7b49774a5b7945471b761712074a5b47570a2a082756261525471b7617120b7a674a582a521a5a15476a275a265a254a270a2ba52a1524210
private theorem box30498_5_gram16_checked : box30498_5_gram16.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box30498_5_gram16_run (by decide +kernel)

def box30498_5_gram14 : Tree 12 := .split 26 0x74a542a571a521a540a5a15461525471421074a521a540a5a1545471712070a250a2a082a07282a521a570a5a15465a250a254a1 2 10 (-77427599344694) box30498_5_gram15 box30498_5_gram16
private theorem box30498_5_gram14_checked : box30498_5_gram14.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box30498_5_gram14_run box30498_5_gram14_left_eq box30498_5_gram14_right_eq box30498_5_gram15_checked box30498_5_gram16_checked

private def box30498_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram13_right.bind (run row30498Orientation.signs 6 0x615270a5a154756254a165a2))).map Grid.toRows)
private def box30498_5_gram17_run0 : Option (Grid 12) := box30498_5_gram17_run0Rows.map Grid.ofRows
private theorem box30498_5_gram17_run0_eq : (box30498_5_gram13_right.bind (run row30498Orientation.signs 6 0x615270a5a154756254a165a2)) = box30498_5_gram17_run0 := by decide +kernel

private theorem box30498_5_gram17_run : box30498_5_gram13_right.bind (run row30498Orientation.signs 6 0x615270a5a154756254a165a2) = box30498_5_gram17_run0 :=
  box30498_5_gram17_run0_eq

private def box30498_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram17_run0 0 0 2 10 (-77427599344694) false).map Grid.toRows)
private def box30498_5_gram17_left : Option (Grid 12) := box30498_5_gram17_leftRows.map Grid.ofRows
private theorem box30498_5_gram17_left_eq : splitChild? row30498Orientation.signs box30498_5_gram17_run0 0 0 2 10 (-77427599344694) false = box30498_5_gram17_left := by decide +kernel

private def box30498_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram17_run0 0 0 2 10 (-77427599344694) true).map Grid.toRows)
private def box30498_5_gram17_right : Option (Grid 12) := box30498_5_gram17_rightRows.map Grid.ofRows
private theorem box30498_5_gram17_right_eq : splitChild? row30498Orientation.signs box30498_5_gram17_run0 0 0 2 10 (-77427599344694) true = box30498_5_gram17_right := by decide +kernel

private def box30498_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram17_left.bind (run row30498Orientation.signs 27 0x74b5b795b7949574b4715471b761712095b7b49774a5b475b765b76275626152547121507120b26576a275a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_5_gram18_run0 : Option (Grid 12) := box30498_5_gram18_run0Rows.map Grid.ofRows
private theorem box30498_5_gram18_run0_eq : (box30498_5_gram17_left.bind (run row30498Orientation.signs 27 0x74b5b795b7949574b4715471b761712095b7b49774a5b475b765b76275626152547121507120b26576a275a265a270a250a2a082a072)) = box30498_5_gram18_run0 := by decide +kernel

private theorem box30498_5_gram18_run : box30498_5_gram17_left.bind (run row30498Orientation.signs 27 0x74b5b795b7949574b4715471b761712095b7b49774a5b475b765b76275626152547121507120b26576a275a265a270a250a2a082a072) = box30498_5_gram18_run0 :=
  box30498_5_gram18_run0_eq

def box30498_5_gram18 : Tree 12 := .close 27 0x74b5b795b7949574b4715471b761712095b7b49774a5b475b765b76275626152547121507120b26576a275a265a270a250a2a082a072
private theorem box30498_5_gram18_checked : box30498_5_gram18.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box30498_5_gram18_run (by decide +kernel)

private def box30498_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram17_right.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a6ba75b17591a4b79474a5a975b475b7945471712095b774a521a5b475b765a15470a2a082b7627562ba52a1525471b7616150712082a521a5b26576a265a270a250a2a072a152))).map Grid.toRows)
private def box30498_5_gram19_run0 : Option (Grid 12) := box30498_5_gram19_run0Rows.map Grid.ofRows
private theorem box30498_5_gram19_run0_eq : (box30498_5_gram17_right.bind (run row30498Orientation.signs 32 0x754171b954b7b497b7a6ba75b17591a4b79474a5a975b475b7945471712095b774a521a5b475b765a15470a2a082b7627562ba52a1525471b7616150712082a521a5b26576a265a270a250a2a072a152)) = box30498_5_gram19_run0 := by decide +kernel

private def box30498_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram19_run0.bind (run row30498Orientation.signs 8 0x754171b954b7b497b7a6ba75b17591a4))).map Grid.toRows)
private def box30498_5_gram19_run32 : Option (Grid 12) := box30498_5_gram19_run32Rows.map Grid.ofRows
private theorem box30498_5_gram19_run32_eq : (box30498_5_gram19_run0.bind (run row30498Orientation.signs 8 0x754171b954b7b497b7a6ba75b17591a4)) = box30498_5_gram19_run32 := by decide +kernel

private theorem box30498_5_gram19_run : box30498_5_gram17_right.bind (run row30498Orientation.signs 40 0x754171b954b7b497b7a6ba75b17591a4b79474a5a975b475b7945471712095b774a521a5b475b765a15470a2a082b7627562ba52a1525471b7616150712082a521a5b26576a265a270a250a2a072a152) = box30498_5_gram19_run32 :=
  run_from_eq row30498Orientation.signs 32 8 0x754171b954b7b497b7a6ba75b17591a4b79474a5a975b475b7945471712095b774a521a5b475b765a15470a2a082b7627562ba52a1525471b7616150712082a521a5b26576a265a270a250a2a072a152 box30498_5_gram19_run0_eq (box30498_5_gram19_run32_eq)

def box30498_5_gram19 : Tree 12 := .close 40 0x754171b954b7b497b7a6ba75b17591a4b79474a5a975b475b7945471712095b774a521a5b475b765a15470a2a082b7627562ba52a1525471b7616150712082a521a5b26576a265a270a250a2a072a152
private theorem box30498_5_gram19_checked : box30498_5_gram19.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box30498_5_gram19_run (by decide +kernel)

def box30498_5_gram17 : Tree 12 := .split 6 0x615270a5a154756254a165a2 2 10 (-77427599344694) box30498_5_gram18 box30498_5_gram19
private theorem box30498_5_gram17_checked : box30498_5_gram17.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box30498_5_gram17_run box30498_5_gram17_left_eq box30498_5_gram17_right_eq box30498_5_gram18_checked box30498_5_gram19_checked

def box30498_5_gram13 : Tree 12 := .split 6 0xa152215065a776a250a2a062 5 10 (39408309462277) box30498_5_gram14 box30498_5_gram17
private theorem box30498_5_gram13_checked : box30498_5_gram13.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box30498_5_gram13_run box30498_5_gram13_left_eq box30498_5_gram13_right_eq box30498_5_gram14_checked box30498_5_gram17_checked

def box30498_5_gram5 : Tree 12 := .split 0 0x0 2 10 (-89116408366095) box30498_5_gram6 box30498_5_gram13
private theorem box30498_5_gram5_checked : box30498_5_gram5.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box30498_5_gram5_run box30498_5_gram5_left_eq box30498_5_gram5_right_eq box30498_5_gram6_checked box30498_5_gram13_checked

private theorem box30498_5_gram20_run : box30498_5_gram4_right.bind (run row30498Orientation.signs 0 0x0) = box30498_5_gram4_right :=
  run_from_zero row30498Orientation.signs 0 box30498_5_gram4_right

private def box30498_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram4_right 0 0 2 10 (-89116408366095) false).map Grid.toRows)
private def box30498_5_gram20_left : Option (Grid 12) := box30498_5_gram20_leftRows.map Grid.ofRows
private theorem box30498_5_gram20_left_eq : splitChild? row30498Orientation.signs box30498_5_gram4_right 0 0 2 10 (-89116408366095) false = box30498_5_gram20_left := by decide +kernel

private def box30498_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram4_right 0 0 2 10 (-89116408366095) true).map Grid.toRows)
private def box30498_5_gram20_right : Option (Grid 12) := box30498_5_gram20_rightRows.map Grid.ofRows
private theorem box30498_5_gram20_right_eq : splitChild? row30498Orientation.signs box30498_5_gram4_right 0 0 2 10 (-89116408366095) true = box30498_5_gram20_right := by decide +kernel

private def box30498_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram20_left.bind (run row30498Orientation.signs 7 0x50a2a072607270a676a2a082a072))).map Grid.toRows)
private def box30498_5_gram21_run0 : Option (Grid 12) := box30498_5_gram21_run0Rows.map Grid.ofRows
private theorem box30498_5_gram21_run0_eq : (box30498_5_gram20_left.bind (run row30498Orientation.signs 7 0x50a2a072607270a676a2a082a072)) = box30498_5_gram21_run0 := by decide +kernel

private theorem box30498_5_gram21_run : box30498_5_gram20_left.bind (run row30498Orientation.signs 7 0x50a2a072607270a676a2a082a072) = box30498_5_gram21_run0 :=
  box30498_5_gram21_run0_eq

private def box30498_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram21_run0 0 0 5 10 (80257819911459) false).map Grid.toRows)
private def box30498_5_gram21_left : Option (Grid 12) := box30498_5_gram21_leftRows.map Grid.ofRows
private theorem box30498_5_gram21_left_eq : splitChild? row30498Orientation.signs box30498_5_gram21_run0 0 0 5 10 (80257819911459) false = box30498_5_gram21_left := by decide +kernel

private def box30498_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram21_run0 0 0 5 10 (80257819911459) true).map Grid.toRows)
private def box30498_5_gram21_right : Option (Grid 12) := box30498_5_gram21_rightRows.map Grid.ofRows
private theorem box30498_5_gram21_right_eq : splitChild? row30498Orientation.signs box30498_5_gram21_run0 0 0 5 10 (80257819911459) true = box30498_5_gram21_right := by decide +kernel

private def box30498_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram21_left.bind (run row30498Orientation.signs 4 0x65a050a8b7a5b2a5))).map Grid.toRows)
private def box30498_5_gram22_run0 : Option (Grid 12) := box30498_5_gram22_run0Rows.map Grid.ofRows
private theorem box30498_5_gram22_run0_eq : (box30498_5_gram21_left.bind (run row30498Orientation.signs 4 0x65a050a8b7a5b2a5)) = box30498_5_gram22_run0 := by decide +kernel

private theorem box30498_5_gram22_run : box30498_5_gram21_left.bind (run row30498Orientation.signs 4 0x65a050a8b7a5b2a5) = box30498_5_gram22_run0 :=
  box30498_5_gram22_run0_eq

private def box30498_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram22_run0 0 0 2 10 (-100805217387497) false).map Grid.toRows)
private def box30498_5_gram22_left : Option (Grid 12) := box30498_5_gram22_leftRows.map Grid.ofRows
private theorem box30498_5_gram22_left_eq : splitChild? row30498Orientation.signs box30498_5_gram22_run0 0 0 2 10 (-100805217387497) false = box30498_5_gram22_left := by decide +kernel

private def box30498_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram22_run0 0 0 2 10 (-100805217387497) true).map Grid.toRows)
private def box30498_5_gram22_right : Option (Grid 12) := box30498_5_gram22_rightRows.map Grid.ofRows
private theorem box30498_5_gram22_right_eq : splitChild? row30498Orientation.signs box30498_5_gram22_run0 0 0 2 10 (-100805217387497) true = box30498_5_gram22_right := by decide +kernel

private def box30498_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram22_left.bind (run row30498Orientation.signs 19 0x54a0541054974051504140ba95b754b7b497ba62b7627562b052b2a6b2a576a265a250a2a072))).map Grid.toRows)
private def box30498_5_gram23_run0 : Option (Grid 12) := box30498_5_gram23_run0Rows.map Grid.ofRows
private theorem box30498_5_gram23_run0_eq : (box30498_5_gram22_left.bind (run row30498Orientation.signs 19 0x54a0541054974051504140ba95b754b7b497ba62b7627562b052b2a6b2a576a265a250a2a072)) = box30498_5_gram23_run0 := by decide +kernel

private theorem box30498_5_gram23_run : box30498_5_gram22_left.bind (run row30498Orientation.signs 19 0x54a0541054974051504140ba95b754b7b497ba62b7627562b052b2a6b2a576a265a250a2a072) = box30498_5_gram23_run0 :=
  box30498_5_gram23_run0_eq

def box30498_5_gram23 : Tree 12 := .close 19 0x54a0541054974051504140ba95b754b7b497ba62b7627562b052b2a6b2a576a265a250a2a072
private theorem box30498_5_gram23_checked : box30498_5_gram23.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box30498_5_gram23_run (by decide +kernel)

private def box30498_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram22_right.bind (run row30498Orientation.signs 27 0xa051a17550a4a194719440515497a9759175712040ba95b7b497b0a5ba7570a2a082b7627562b052215082a5b26576a265a250a2a072))).map Grid.toRows)
private def box30498_5_gram24_run0 : Option (Grid 12) := box30498_5_gram24_run0Rows.map Grid.ofRows
private theorem box30498_5_gram24_run0_eq : (box30498_5_gram22_right.bind (run row30498Orientation.signs 27 0xa051a17550a4a194719440515497a9759175712040ba95b7b497b0a5ba7570a2a082b7627562b052215082a5b26576a265a250a2a072)) = box30498_5_gram24_run0 := by decide +kernel

private theorem box30498_5_gram24_run : box30498_5_gram22_right.bind (run row30498Orientation.signs 27 0xa051a17550a4a194719440515497a9759175712040ba95b7b497b0a5ba7570a2a082b7627562b052215082a5b26576a265a250a2a072) = box30498_5_gram24_run0 :=
  box30498_5_gram24_run0_eq

def box30498_5_gram24 : Tree 12 := .close 27 0xa051a17550a4a194719440515497a9759175712040ba95b7b497b0a5ba7570a2a082b7627562b052215082a5b26576a265a250a2a072
private theorem box30498_5_gram24_checked : box30498_5_gram24.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box30498_5_gram24_run (by decide +kernel)

def box30498_5_gram22 : Tree 12 := .split 4 0x65a050a8b7a5b2a5 2 10 (-100805217387497) box30498_5_gram23 box30498_5_gram24
private theorem box30498_5_gram22_checked : box30498_5_gram22.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box30498_5_gram22_run box30498_5_gram22_left_eq box30498_5_gram22_right_eq box30498_5_gram23_checked box30498_5_gram24_checked

private def box30498_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram21_right.bind (run row30498Orientation.signs 3 0xb762b7a5b2a5))).map Grid.toRows)
private def box30498_5_gram25_run0 : Option (Grid 12) := box30498_5_gram25_run0Rows.map Grid.ofRows
private theorem box30498_5_gram25_run0_eq : (box30498_5_gram21_right.bind (run row30498Orientation.signs 3 0xb762b7a5b2a5)) = box30498_5_gram25_run0 := by decide +kernel

private theorem box30498_5_gram25_run : box30498_5_gram21_right.bind (run row30498Orientation.signs 3 0xb762b7a5b2a5) = box30498_5_gram25_run0 :=
  box30498_5_gram25_run0_eq

private def box30498_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram25_run0 0 0 2 10 (-100805217387497) false).map Grid.toRows)
private def box30498_5_gram25_left : Option (Grid 12) := box30498_5_gram25_leftRows.map Grid.ofRows
private theorem box30498_5_gram25_left_eq : splitChild? row30498Orientation.signs box30498_5_gram25_run0 0 0 2 10 (-100805217387497) false = box30498_5_gram25_left := by decide +kernel

private def box30498_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram25_run0 0 0 2 10 (-100805217387497) true).map Grid.toRows)
private def box30498_5_gram25_right : Option (Grid 12) := box30498_5_gram25_rightRows.map Grid.ofRows
private theorem box30498_5_gram25_right_eq : splitChild? row30498Orientation.signs box30498_5_gram25_run0 0 0 2 10 (-100805217387497) true = box30498_5_gram25_right := by decide +kernel

private def box30498_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram25_left.bind (run row30498Orientation.signs 13 0x504140ba54b7b497ba62b762b05250a8b2a6b2a576a250a2a072))).map Grid.toRows)
private def box30498_5_gram26_run0 : Option (Grid 12) := box30498_5_gram26_run0Rows.map Grid.ofRows
private theorem box30498_5_gram26_run0_eq : (box30498_5_gram25_left.bind (run row30498Orientation.signs 13 0x504140ba54b7b497ba62b762b05250a8b2a6b2a576a250a2a072)) = box30498_5_gram26_run0 := by decide +kernel

private theorem box30498_5_gram26_run : box30498_5_gram25_left.bind (run row30498Orientation.signs 13 0x504140ba54b7b497ba62b762b05250a8b2a6b2a576a250a2a072) = box30498_5_gram26_run0 :=
  box30498_5_gram26_run0_eq

def box30498_5_gram26 : Tree 12 := .close 13 0x504140ba54b7b497ba62b762b05250a8b2a6b2a576a250a2a072
private theorem box30498_5_gram26_checked : box30498_5_gram26.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box30498_5_gram26_run (by decide +kernel)

private def box30498_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram25_right.bind (run row30498Orientation.signs 32 0xa0b5b0a45041ba4040a6b475a0b4b0526052504164a054a06480ba6040a684a56475a0b4b05240515041541040ba5497b05240515041ba6040ba95b7b49754976072b762b05250a895b776a275a265a250a2a072ba62))).map Grid.toRows)
private def box30498_5_gram27_run0 : Option (Grid 12) := box30498_5_gram27_run0Rows.map Grid.ofRows
private theorem box30498_5_gram27_run0_eq : (box30498_5_gram25_right.bind (run row30498Orientation.signs 32 0xa0b5b0a45041ba4040a6b475a0b4b0526052504164a054a06480ba6040a684a56475a0b4b05240515041541040ba5497b05240515041ba6040ba95b7b49754976072b762b05250a895b776a275a265a250a2a072ba62)) = box30498_5_gram27_run0 := by decide +kernel

private def box30498_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram27_run0.bind (run row30498Orientation.signs 11 0xa0b5b0a45041ba4040a6b475a0b4b0526052504164a0))).map Grid.toRows)
private def box30498_5_gram27_run32 : Option (Grid 12) := box30498_5_gram27_run32Rows.map Grid.ofRows
private theorem box30498_5_gram27_run32_eq : (box30498_5_gram27_run0.bind (run row30498Orientation.signs 11 0xa0b5b0a45041ba4040a6b475a0b4b0526052504164a0)) = box30498_5_gram27_run32 := by decide +kernel

private theorem box30498_5_gram27_run : box30498_5_gram25_right.bind (run row30498Orientation.signs 43 0xa0b5b0a45041ba4040a6b475a0b4b0526052504164a054a06480ba6040a684a56475a0b4b05240515041541040ba5497b05240515041ba6040ba95b7b49754976072b762b05250a895b776a275a265a250a2a072ba62) = box30498_5_gram27_run32 :=
  run_from_eq row30498Orientation.signs 32 11 0xa0b5b0a45041ba4040a6b475a0b4b0526052504164a054a06480ba6040a684a56475a0b4b05240515041541040ba5497b05240515041ba6040ba95b7b49754976072b762b05250a895b776a275a265a250a2a072ba62 box30498_5_gram27_run0_eq (box30498_5_gram27_run32_eq)

def box30498_5_gram27 : Tree 12 := .close 43 0xa0b5b0a45041ba4040a6b475a0b4b0526052504164a054a06480ba6040a684a56475a0b4b05240515041541040ba5497b05240515041ba6040ba95b7b49754976072b762b05250a895b776a275a265a250a2a072ba62
private theorem box30498_5_gram27_checked : box30498_5_gram27.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box30498_5_gram27_run (by decide +kernel)

def box30498_5_gram25 : Tree 12 := .split 3 0xb762b7a5b2a5 2 10 (-100805217387497) box30498_5_gram26 box30498_5_gram27
private theorem box30498_5_gram25_checked : box30498_5_gram25.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box30498_5_gram25_run box30498_5_gram25_left_eq box30498_5_gram25_right_eq box30498_5_gram26_checked box30498_5_gram27_checked

def box30498_5_gram21 : Tree 12 := .split 7 0x50a2a072607270a676a2a082a072 5 10 (80257819911459) box30498_5_gram22 box30498_5_gram25
private theorem box30498_5_gram21_checked : box30498_5_gram21.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box30498_5_gram21_run box30498_5_gram21_left_eq box30498_5_gram21_right_eq box30498_5_gram22_checked box30498_5_gram25_checked

private def box30498_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram20_right.bind (run row30498Orientation.signs 3 0xa072876276a2))).map Grid.toRows)
private def box30498_5_gram28_run0 : Option (Grid 12) := box30498_5_gram28_run0Rows.map Grid.ofRows
private theorem box30498_5_gram28_run0_eq : (box30498_5_gram20_right.bind (run row30498Orientation.signs 3 0xa072876276a2)) = box30498_5_gram28_run0 := by decide +kernel

private theorem box30498_5_gram28_run : box30498_5_gram20_right.bind (run row30498Orientation.signs 3 0xa072876276a2) = box30498_5_gram28_run0 :=
  box30498_5_gram28_run0_eq

private def box30498_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram28_run0 0 0 5 10 (80257819911459) false).map Grid.toRows)
private def box30498_5_gram28_left : Option (Grid 12) := box30498_5_gram28_leftRows.map Grid.ofRows
private theorem box30498_5_gram28_left_eq : splitChild? row30498Orientation.signs box30498_5_gram28_run0 0 0 5 10 (80257819911459) false = box30498_5_gram28_left := by decide +kernel

private def box30498_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram28_run0 0 0 5 10 (80257819911459) true).map Grid.toRows)
private def box30498_5_gram28_right : Option (Grid 12) := box30498_5_gram28_rightRows.map Grid.ofRows
private theorem box30498_5_gram28_right_eq : splitChild? row30498Orientation.signs box30498_5_gram28_run0 0 0 5 10 (80257819911459) true = box30498_5_gram28_right := by decide +kernel

private def box30498_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram28_left.bind (run row30498Orientation.signs 7 0x70a6a082b76265a7b7a5b2a582a5))).map Grid.toRows)
private def box30498_5_gram29_run0 : Option (Grid 12) := box30498_5_gram29_run0Rows.map Grid.ofRows
private theorem box30498_5_gram29_run0_eq : (box30498_5_gram28_left.bind (run row30498Orientation.signs 7 0x70a6a082b76265a7b7a5b2a582a5)) = box30498_5_gram29_run0 := by decide +kernel

private theorem box30498_5_gram29_run : box30498_5_gram28_left.bind (run row30498Orientation.signs 7 0x70a6a082b76265a7b7a5b2a582a5) = box30498_5_gram29_run0 :=
  box30498_5_gram29_run0_eq

private def box30498_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram29_run0 0 0 2 10 (-77427599344694) false).map Grid.toRows)
private def box30498_5_gram29_left : Option (Grid 12) := box30498_5_gram29_leftRows.map Grid.ofRows
private theorem box30498_5_gram29_left_eq : splitChild? row30498Orientation.signs box30498_5_gram29_run0 0 0 2 10 (-77427599344694) false = box30498_5_gram29_left := by decide +kernel

private def box30498_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram29_run0 0 0 2 10 (-77427599344694) true).map Grid.toRows)
private def box30498_5_gram29_right : Option (Grid 12) := box30498_5_gram29_rightRows.map Grid.ofRows
private theorem box30498_5_gram29_right_eq : splitChild? row30498Orientation.signs box30498_5_gram29_run0 0 0 2 10 (-77427599344694) true = box30498_5_gram29_right := by decide +kernel

private def box30498_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram29_left.bind (run row30498Orientation.signs 32 0x74b5b795957454717120b497219792a696b574a592a571a5967595a491a4a194a954547171a5a1759175a194719471205497a975917591a42150a120712095b7a975b76570a250a2a0827562215095b782a5b76576a275a265a250a2a082a072))).map Grid.toRows)
private def box30498_5_gram30_run0 : Option (Grid 12) := box30498_5_gram30_run0Rows.map Grid.ofRows
private theorem box30498_5_gram30_run0_eq : (box30498_5_gram29_left.bind (run row30498Orientation.signs 32 0x74b5b795957454717120b497219792a696b574a592a571a5967595a491a4a194a954547171a5a1759175a194719471205497a975917591a42150a120712095b7a975b76570a250a2a0827562215095b782a5b76576a275a265a250a2a082a072)) = box30498_5_gram30_run0 := by decide +kernel

private def box30498_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram30_run0.bind (run row30498Orientation.signs 16 0x74b5b795957454717120b497219792a696b574a592a571a5967595a491a4a194))).map Grid.toRows)
private def box30498_5_gram30_run32 : Option (Grid 12) := box30498_5_gram30_run32Rows.map Grid.ofRows
private theorem box30498_5_gram30_run32_eq : (box30498_5_gram30_run0.bind (run row30498Orientation.signs 16 0x74b5b795957454717120b497219792a696b574a592a571a5967595a491a4a194)) = box30498_5_gram30_run32 := by decide +kernel

private theorem box30498_5_gram30_run : box30498_5_gram29_left.bind (run row30498Orientation.signs 48 0x74b5b795957454717120b497219792a696b574a592a571a5967595a491a4a194a954547171a5a1759175a194719471205497a975917591a42150a120712095b7a975b76570a250a2a0827562215095b782a5b76576a275a265a250a2a082a072) = box30498_5_gram30_run32 :=
  run_from_eq row30498Orientation.signs 32 16 0x74b5b795957454717120b497219792a696b574a592a571a5967595a491a4a194a954547171a5a1759175a194719471205497a975917591a42150a120712095b7a975b76570a250a2a0827562215095b782a5b76576a275a265a250a2a082a072 box30498_5_gram30_run0_eq (box30498_5_gram30_run32_eq)

def box30498_5_gram30 : Tree 12 := .close 48 0x74b5b795957454717120b497219792a696b574a592a571a5967595a491a4a194a954547171a5a1759175a194719471205497a975917591a42150a120712095b7a975b76570a250a2a0827562215095b782a5b76576a275a265a250a2a082a072
private theorem box30498_5_gram30_checked : box30498_5_gram30.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box30498_5_gram30_run (by decide +kernel)

private def box30498_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram29_right.bind (run row30498Orientation.signs 32 0x719696b597a5917591a461a49574a154715464a274929672756264526152a9425471425165b995b796a792a75497429797a692a696b574a571a5b795a9759574a154a9425471425195b7549792a696b574a5b795a9759675719495749274a9545471425195b7549774a542a592759175b79471949574547195b7549774a571a5a975b4759175b794a154a15254717120549774a521a5b475a15454717120549754a1215095b7b76570a250a2a082b7627562a152215042a782a5b26576a265a250a2a072))).map Grid.toRows)
private def box30498_5_gram31_run0 : Option (Grid 12) := box30498_5_gram31_run0Rows.map Grid.ofRows
private theorem box30498_5_gram31_run0_eq : (box30498_5_gram29_right.bind (run row30498Orientation.signs 32 0x719696b597a5917591a461a49574a154715464a274929672756264526152a9425471425165b995b796a792a75497429797a692a696b574a571a5b795a9759574a154a9425471425195b7549792a696b574a5b795a9759675719495749274a9545471425195b7549774a542a592759175b79471949574547195b7549774a571a5a975b4759175b794a154a15254717120549774a521a5b475a15454717120549754a1215095b7b76570a250a2a082b7627562a152215042a782a5b26576a265a250a2a072)) = box30498_5_gram31_run0 := by decide +kernel

private def box30498_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram31_run0.bind (run row30498Orientation.signs 32 0x719696b597a5917591a461a49574a154715464a274929672756264526152a9425471425165b995b796a792a75497429797a692a696b574a571a5b795a9759574a154a9425471425195b7549792a696b574a5b795a9759675719495749274a9545471425195b7549774a542a592759175b79471949574547195b7549774a571a5a975b475))).map Grid.toRows)
private def box30498_5_gram31_run32 : Option (Grid 12) := box30498_5_gram31_run32Rows.map Grid.ofRows
private theorem box30498_5_gram31_run32_eq : (box30498_5_gram31_run0.bind (run row30498Orientation.signs 32 0x719696b597a5917591a461a49574a154715464a274929672756264526152a9425471425165b995b796a792a75497429797a692a696b574a571a5b795a9759574a154a9425471425195b7549792a696b574a5b795a9759675719495749274a9545471425195b7549774a542a592759175b79471949574547195b7549774a571a5a975b475)) = box30498_5_gram31_run32 := by decide +kernel

private def box30498_5_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram31_run32.bind (run row30498Orientation.signs 32 0x719696b597a5917591a461a49574a154715464a274929672756264526152a9425471425165b995b796a792a75497429797a692a696b574a571a5b795a9759574a154a942))).map Grid.toRows)
private def box30498_5_gram31_run64 : Option (Grid 12) := box30498_5_gram31_run64Rows.map Grid.ofRows
private theorem box30498_5_gram31_run64_eq : (box30498_5_gram31_run32.bind (run row30498Orientation.signs 32 0x719696b597a5917591a461a49574a154715464a274929672756264526152a9425471425165b995b796a792a75497429797a692a696b574a571a5b795a9759574a154a942)) = box30498_5_gram31_run64 := by decide +kernel

private def box30498_5_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram31_run64.bind (run row30498Orientation.signs 2 0x719696b5))).map Grid.toRows)
private def box30498_5_gram31_run96 : Option (Grid 12) := box30498_5_gram31_run96Rows.map Grid.ofRows
private theorem box30498_5_gram31_run96_eq : (box30498_5_gram31_run64.bind (run row30498Orientation.signs 2 0x719696b5)) = box30498_5_gram31_run96 := by decide +kernel

private theorem box30498_5_gram31_run : box30498_5_gram29_right.bind (run row30498Orientation.signs 98 0x719696b597a5917591a461a49574a154715464a274929672756264526152a9425471425165b995b796a792a75497429797a692a696b574a571a5b795a9759574a154a9425471425195b7549792a696b574a5b795a9759675719495749274a9545471425195b7549774a542a592759175b79471949574547195b7549774a571a5a975b4759175b794a154a15254717120549774a521a5b475a15454717120549754a1215095b7b76570a250a2a082b7627562a152215042a782a5b26576a265a250a2a072) = box30498_5_gram31_run96 :=
  run_from_eq row30498Orientation.signs 32 66 0x719696b597a5917591a461a49574a154715464a274929672756264526152a9425471425165b995b796a792a75497429797a692a696b574a571a5b795a9759574a154a9425471425195b7549792a696b574a5b795a9759675719495749274a9545471425195b7549774a542a592759175b79471949574547195b7549774a571a5a975b4759175b794a154a15254717120549774a521a5b475a15454717120549754a1215095b7b76570a250a2a082b7627562a152215042a782a5b26576a265a250a2a072 box30498_5_gram31_run0_eq (run_from_eq row30498Orientation.signs 32 34 0x719696b597a5917591a461a49574a154715464a274929672756264526152a9425471425165b995b796a792a75497429797a692a696b574a571a5b795a9759574a154a9425471425195b7549792a696b574a5b795a9759675719495749274a9545471425195b7549774a542a592759175b79471949574547195b7549774a571a5a975b475 box30498_5_gram31_run32_eq (run_from_eq row30498Orientation.signs 32 2 0x719696b597a5917591a461a49574a154715464a274929672756264526152a9425471425165b995b796a792a75497429797a692a696b574a571a5b795a9759574a154a942 box30498_5_gram31_run64_eq (box30498_5_gram31_run96_eq)))

def box30498_5_gram31 : Tree 12 := .close 98 0x719696b597a5917591a461a49574a154715464a274929672756264526152a9425471425165b995b796a792a75497429797a692a696b574a571a5b795a9759574a154a9425471425195b7549792a696b574a5b795a9759675719495749274a9545471425195b7549774a542a592759175b79471949574547195b7549774a571a5a975b4759175b794a154a15254717120549774a521a5b475a15454717120549754a1215095b7b76570a250a2a082b7627562a152215042a782a5b26576a265a250a2a072
private theorem box30498_5_gram31_checked : box30498_5_gram31.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box30498_5_gram31_run (by decide +kernel)

def box30498_5_gram29 : Tree 12 := .split 7 0x70a6a082b76265a7b7a5b2a582a5 2 10 (-77427599344694) box30498_5_gram30 box30498_5_gram31
private theorem box30498_5_gram29_checked : box30498_5_gram29.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box30498_5_gram29_run box30498_5_gram29_left_eq box30498_5_gram29_right_eq box30498_5_gram30_checked box30498_5_gram31_checked

private def box30498_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram28_right.bind (run row30498Orientation.signs 1 0x70a6))).map Grid.toRows)
private def box30498_5_gram32_run0 : Option (Grid 12) := box30498_5_gram32_run0Rows.map Grid.ofRows
private theorem box30498_5_gram32_run0_eq : (box30498_5_gram28_right.bind (run row30498Orientation.signs 1 0x70a6)) = box30498_5_gram32_run0 := by decide +kernel

private theorem box30498_5_gram32_run : box30498_5_gram28_right.bind (run row30498Orientation.signs 1 0x70a6) = box30498_5_gram32_run0 :=
  box30498_5_gram32_run0_eq

private def box30498_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram32_run0 0 0 2 10 (-77427599344694) false).map Grid.toRows)
private def box30498_5_gram32_left : Option (Grid 12) := box30498_5_gram32_leftRows.map Grid.ofRows
private theorem box30498_5_gram32_left_eq : splitChild? row30498Orientation.signs box30498_5_gram32_run0 0 0 2 10 (-77427599344694) false = box30498_5_gram32_left := by decide +kernel

private def box30498_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram32_run0 0 0 2 10 (-77427599344694) true).map Grid.toRows)
private def box30498_5_gram32_right : Option (Grid 12) := box30498_5_gram32_rightRows.map Grid.ofRows
private theorem box30498_5_gram32_right_eq : splitChild? row30498Orientation.signs box30498_5_gram32_run0 0 0 2 10 (-77427599344694) true = box30498_5_gram32_right := by decide +kernel

private def box30498_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram32_left.bind (run row30498Orientation.signs 7 0xa072607265a776a275a270a2a072))).map Grid.toRows)
private def box30498_5_gram33_run0 : Option (Grid 12) := box30498_5_gram33_run0Rows.map Grid.ofRows
private theorem box30498_5_gram33_run0_eq : (box30498_5_gram32_left.bind (run row30498Orientation.signs 7 0xa072607265a776a275a270a2a072)) = box30498_5_gram33_run0 := by decide +kernel

private theorem box30498_5_gram33_run : box30498_5_gram32_left.bind (run row30498Orientation.signs 7 0xa072607265a776a275a270a2a072) = box30498_5_gram33_run0 :=
  box30498_5_gram33_run0_eq

private def box30498_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram33_run0 0 0 5 10 (90470197523755) false).map Grid.toRows)
private def box30498_5_gram33_left : Option (Grid 12) := box30498_5_gram33_leftRows.map Grid.ofRows
private theorem box30498_5_gram33_left_eq : splitChild? row30498Orientation.signs box30498_5_gram33_run0 0 0 5 10 (90470197523755) false = box30498_5_gram33_left := by decide +kernel

private def box30498_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram33_run0 0 0 5 10 (90470197523755) true).map Grid.toRows)
private def box30498_5_gram33_right : Option (Grid 12) := box30498_5_gram33_rightRows.map Grid.ofRows
private theorem box30498_5_gram33_right_eq : splitChild? row30498Orientation.signs box30498_5_gram33_run0 0 0 5 10 (90470197523755) true = box30498_5_gram33_right := by decide +kernel

private def box30498_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram33_left.bind (run row30498Orientation.signs 23 0xa0544051504154a0541040a550a440515041549740ba95b7b497ba75a082b7627562b052b7a5b2a5b26565a250a2))).map Grid.toRows)
private def box30498_5_gram34_run0 : Option (Grid 12) := box30498_5_gram34_run0Rows.map Grid.ofRows
private theorem box30498_5_gram34_run0_eq : (box30498_5_gram33_left.bind (run row30498Orientation.signs 23 0xa0544051504154a0541040a550a440515041549740ba95b7b497ba75a082b7627562b052b7a5b2a5b26565a250a2)) = box30498_5_gram34_run0 := by decide +kernel

private theorem box30498_5_gram34_run : box30498_5_gram33_left.bind (run row30498Orientation.signs 23 0xa0544051504154a0541040a550a440515041549740ba95b7b497ba75a082b7627562b052b7a5b2a5b26565a250a2) = box30498_5_gram34_run0 :=
  box30498_5_gram34_run0_eq

def box30498_5_gram34 : Tree 12 := .close 23 0xa0544051504154a0541040a550a440515041549740ba95b7b497ba75a082b7627562b052b7a5b2a5b26565a250a2
private theorem box30498_5_gram34_checked : box30498_5_gram34.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram33_left = true :=
  Tree.checkToFrom_close_eq box30498_5_gram34_run (by decide +kernel)

private def box30498_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram33_right.bind (run row30498Orientation.signs 32 0x957696b595749783984254a042a098a592a595749274a95484a2a042504154a042a04280541042a640a6504184a064a0648084a5541040a6648084a54051549792b6a975967595b7807350a2a0826082b762b7a587a5b2a582a5b26575a265a2))).map Grid.toRows)
private def box30498_5_gram35_run0 : Option (Grid 12) := box30498_5_gram35_run0Rows.map Grid.ofRows
private theorem box30498_5_gram35_run0_eq : (box30498_5_gram33_right.bind (run row30498Orientation.signs 32 0x957696b595749783984254a042a098a592a595749274a95484a2a042504154a042a04280541042a640a6504184a064a0648084a5541040a6648084a54051549792b6a975967595b7807350a2a0826082b762b7a587a5b2a582a5b26575a265a2)) = box30498_5_gram35_run0 := by decide +kernel

private def box30498_5_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram35_run0.bind (run row30498Orientation.signs 16 0x957696b595749783984254a042a098a592a595749274a95484a2a042504154a0))).map Grid.toRows)
private def box30498_5_gram35_run32 : Option (Grid 12) := box30498_5_gram35_run32Rows.map Grid.ofRows
private theorem box30498_5_gram35_run32_eq : (box30498_5_gram35_run0.bind (run row30498Orientation.signs 16 0x957696b595749783984254a042a098a592a595749274a95484a2a042504154a0)) = box30498_5_gram35_run32 := by decide +kernel

private theorem box30498_5_gram35_run : box30498_5_gram33_right.bind (run row30498Orientation.signs 48 0x957696b595749783984254a042a098a592a595749274a95484a2a042504154a042a04280541042a640a6504184a064a0648084a5541040a6648084a54051549792b6a975967595b7807350a2a0826082b762b7a587a5b2a582a5b26575a265a2) = box30498_5_gram35_run32 :=
  run_from_eq row30498Orientation.signs 32 16 0x957696b595749783984254a042a098a592a595749274a95484a2a042504154a042a04280541042a640a6504184a064a0648084a5541040a6648084a54051549792b6a975967595b7807350a2a0826082b762b7a587a5b2a582a5b26575a265a2 box30498_5_gram35_run0_eq (box30498_5_gram35_run32_eq)

def box30498_5_gram35 : Tree 12 := .close 48 0x957696b595749783984254a042a098a592a595749274a95484a2a042504154a042a04280541042a640a6504184a064a0648084a5541040a6648084a54051549792b6a975967595b7807350a2a0826082b762b7a587a5b2a582a5b26575a265a2
private theorem box30498_5_gram35_checked : box30498_5_gram35.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box30498_5_gram35_run (by decide +kernel)

def box30498_5_gram33 : Tree 12 := .split 7 0xa072607265a776a275a270a2a072 5 10 (90470197523755) box30498_5_gram34 box30498_5_gram35
private theorem box30498_5_gram33_checked : box30498_5_gram33.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box30498_5_gram33_run box30498_5_gram33_left_eq box30498_5_gram33_right_eq box30498_5_gram34_checked box30498_5_gram35_checked

private def box30498_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram32_right.bind (run row30498Orientation.signs 13 0xb762b265a082a07265a742a782a5807387a276a275a270a2a072))).map Grid.toRows)
private def box30498_5_gram36_run0 : Option (Grid 12) := box30498_5_gram36_run0Rows.map Grid.ofRows
private theorem box30498_5_gram36_run0_eq : (box30498_5_gram32_right.bind (run row30498Orientation.signs 13 0xb762b265a082a07265a742a782a5807387a276a275a270a2a072)) = box30498_5_gram36_run0 := by decide +kernel

private theorem box30498_5_gram36_run : box30498_5_gram32_right.bind (run row30498Orientation.signs 13 0xb762b265a082a07265a742a782a5807387a276a275a270a2a072) = box30498_5_gram36_run0 :=
  box30498_5_gram36_run0_eq

private def box30498_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram36_run0 0 0 5 10 (90470197523755) false).map Grid.toRows)
private def box30498_5_gram36_left : Option (Grid 12) := box30498_5_gram36_leftRows.map Grid.ofRows
private theorem box30498_5_gram36_left_eq : splitChild? row30498Orientation.signs box30498_5_gram36_run0 0 0 5 10 (90470197523755) false = box30498_5_gram36_left := by decide +kernel

private def box30498_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram36_run0 0 0 5 10 (90470197523755) true).map Grid.toRows)
private def box30498_5_gram36_right : Option (Grid 12) := box30498_5_gram36_rightRows.map Grid.ofRows
private theorem box30498_5_gram36_right_eq : splitChild? row30498Orientation.signs box30498_5_gram36_run0 0 0 5 10 (90470197523755) true = box30498_5_gram36_right := by decide +kernel

private def box30498_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram36_left.bind (run row30498Orientation.signs 32 0x50a450a24082a0424081547184514251a051405181207120549784a574a542a581a521a5a194547171a540a59175a19471947120917571949174a1522150a12071205497a975917591a450a2a0822150a120712095b7a975807387a270a250a2a082b7627562215095b782a5b765b26575a265a250a2))).map Grid.toRows)
private def box30498_5_gram37_run0 : Option (Grid 12) := box30498_5_gram37_run0Rows.map Grid.ofRows
private theorem box30498_5_gram37_run0_eq : (box30498_5_gram36_left.bind (run row30498Orientation.signs 32 0x50a450a24082a0424081547184514251a051405181207120549784a574a542a581a521a5a194547171a540a59175a19471947120917571949174a1522150a12071205497a975917591a450a2a0822150a120712095b7a975807387a270a250a2a082b7627562215095b782a5b765b26575a265a250a2)) = box30498_5_gram37_run0 := by decide +kernel

private def box30498_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram37_run0.bind (run row30498Orientation.signs 27 0x50a450a24082a0424081547184514251a051405181207120549784a574a542a581a521a5a194547171a540a59175a194719471209175))).map Grid.toRows)
private def box30498_5_gram37_run32 : Option (Grid 12) := box30498_5_gram37_run32Rows.map Grid.ofRows
private theorem box30498_5_gram37_run32_eq : (box30498_5_gram37_run0.bind (run row30498Orientation.signs 27 0x50a450a24082a0424081547184514251a051405181207120549784a574a542a581a521a5a194547171a540a59175a194719471209175)) = box30498_5_gram37_run32 := by decide +kernel

private theorem box30498_5_gram37_run : box30498_5_gram36_left.bind (run row30498Orientation.signs 59 0x50a450a24082a0424081547184514251a051405181207120549784a574a542a581a521a5a194547171a540a59175a19471947120917571949174a1522150a12071205497a975917591a450a2a0822150a120712095b7a975807387a270a250a2a082b7627562215095b782a5b765b26575a265a250a2) = box30498_5_gram37_run32 :=
  run_from_eq row30498Orientation.signs 32 27 0x50a450a24082a0424081547184514251a051405181207120549784a574a542a581a521a5a194547171a540a59175a19471947120917571949174a1522150a12071205497a975917591a450a2a0822150a120712095b7a975807387a270a250a2a082b7627562215095b782a5b765b26575a265a250a2 box30498_5_gram37_run0_eq (box30498_5_gram37_run32_eq)

def box30498_5_gram37 : Tree 12 := .close 59 0x50a450a24082a0424081547184514251a051405181207120549784a574a542a581a521a5a194547171a540a59175a19471947120917571949174a1522150a12071205497a975917591a450a2a0822150a120712095b7a975807387a270a250a2a082b7627562215095b782a5b765b26575a265a250a2
private theorem box30498_5_gram37_checked : box30498_5_gram37.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box30498_5_gram37_run (by decide +kernel)

private def box30498_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram36_right.bind (run row30498Orientation.signs 11 0xb0524051549795b7807387a250a282a5b76575a265a2))).map Grid.toRows)
private def box30498_5_gram38_run0 : Option (Grid 12) := box30498_5_gram38_run0Rows.map Grid.ofRows
private theorem box30498_5_gram38_run0_eq : (box30498_5_gram36_right.bind (run row30498Orientation.signs 11 0xb0524051549795b7807387a250a282a5b76575a265a2)) = box30498_5_gram38_run0 := by decide +kernel

private theorem box30498_5_gram38_run : box30498_5_gram36_right.bind (run row30498Orientation.signs 11 0xb0524051549795b7807387a250a282a5b76575a265a2) = box30498_5_gram38_run0 :=
  box30498_5_gram38_run0_eq

private def box30498_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram38_run0 0 0 2 10 (-71583194833993) false).map Grid.toRows)
private def box30498_5_gram38_left : Option (Grid 12) := box30498_5_gram38_leftRows.map Grid.ofRows
private theorem box30498_5_gram38_left_eq : splitChild? row30498Orientation.signs box30498_5_gram38_run0 0 0 2 10 (-71583194833993) false = box30498_5_gram38_left := by decide +kernel

private def box30498_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_5_gram38_run0 0 0 2 10 (-71583194833993) true).map Grid.toRows)
private def box30498_5_gram38_right : Option (Grid 12) := box30498_5_gram38_rightRows.map Grid.ofRows
private theorem box30498_5_gram38_right_eq : splitChild? row30498Orientation.signs box30498_5_gram38_run0 0 0 2 10 (-71583194833993) true = box30498_5_gram38_right := by decide +kernel

private def box30498_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram38_left.bind (run row30498Orientation.signs 17 0xb0a4b0a2a082ba62405154b7b49782a5b765b265807387a276a275a265a250a2a082))).map Grid.toRows)
private def box30498_5_gram39_run0 : Option (Grid 12) := box30498_5_gram39_run0Rows.map Grid.ofRows
private theorem box30498_5_gram39_run0_eq : (box30498_5_gram38_left.bind (run row30498Orientation.signs 17 0xb0a4b0a2a082ba62405154b7b49782a5b765b265807387a276a275a265a250a2a082)) = box30498_5_gram39_run0 := by decide +kernel

private theorem box30498_5_gram39_run : box30498_5_gram38_left.bind (run row30498Orientation.signs 17 0xb0a4b0a2a082ba62405154b7b49782a5b765b265807387a276a275a265a250a2a082) = box30498_5_gram39_run0 :=
  box30498_5_gram39_run0_eq

def box30498_5_gram39 : Tree 12 := .close 17 0xb0a4b0a2a082ba62405154b7b49782a5b765b265807387a276a275a265a250a2a082
private theorem box30498_5_gram39_checked : box30498_5_gram39.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box30498_5_gram39_run (by decide +kernel)

private def box30498_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_5_gram38_right.bind (run row30498Orientation.signs 19 0x50a4a08240515041541040ba54b7b49782a5ba75b765b065807387a276a275a265a250a2a082))).map Grid.toRows)
private def box30498_5_gram40_run0 : Option (Grid 12) := box30498_5_gram40_run0Rows.map Grid.ofRows
private theorem box30498_5_gram40_run0_eq : (box30498_5_gram38_right.bind (run row30498Orientation.signs 19 0x50a4a08240515041541040ba54b7b49782a5ba75b765b065807387a276a275a265a250a2a082)) = box30498_5_gram40_run0 := by decide +kernel

private theorem box30498_5_gram40_run : box30498_5_gram38_right.bind (run row30498Orientation.signs 19 0x50a4a08240515041541040ba54b7b49782a5ba75b765b065807387a276a275a265a250a2a082) = box30498_5_gram40_run0 :=
  box30498_5_gram40_run0_eq

def box30498_5_gram40 : Tree 12 := .close 19 0x50a4a08240515041541040ba54b7b49782a5ba75b765b065807387a276a275a265a250a2a082
private theorem box30498_5_gram40_checked : box30498_5_gram40.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box30498_5_gram40_run (by decide +kernel)

def box30498_5_gram38 : Tree 12 := .split 11 0xb0524051549795b7807387a250a282a5b76575a265a2 2 10 (-71583194833993) box30498_5_gram39 box30498_5_gram40
private theorem box30498_5_gram38_checked : box30498_5_gram38.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram36_right = true :=
  Tree.checkToFrom_split_eq box30498_5_gram38_run box30498_5_gram38_left_eq box30498_5_gram38_right_eq box30498_5_gram39_checked box30498_5_gram40_checked

def box30498_5_gram36 : Tree 12 := .split 13 0xb762b265a082a07265a742a782a5807387a276a275a270a2a072 5 10 (90470197523755) box30498_5_gram37 box30498_5_gram38
private theorem box30498_5_gram36_checked : box30498_5_gram36.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box30498_5_gram36_run box30498_5_gram36_left_eq box30498_5_gram36_right_eq box30498_5_gram37_checked box30498_5_gram38_checked

def box30498_5_gram32 : Tree 12 := .split 1 0x70a6 2 10 (-77427599344694) box30498_5_gram33 box30498_5_gram36
private theorem box30498_5_gram32_checked : box30498_5_gram32.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box30498_5_gram32_run box30498_5_gram32_left_eq box30498_5_gram32_right_eq box30498_5_gram33_checked box30498_5_gram36_checked

def box30498_5_gram28 : Tree 12 := .split 3 0xa072876276a2 5 10 (80257819911459) box30498_5_gram29 box30498_5_gram32
private theorem box30498_5_gram28_checked : box30498_5_gram28.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box30498_5_gram28_run box30498_5_gram28_left_eq box30498_5_gram28_right_eq box30498_5_gram29_checked box30498_5_gram32_checked

def box30498_5_gram20 : Tree 12 := .split 0 0x0 2 10 (-89116408366095) box30498_5_gram21 box30498_5_gram28
private theorem box30498_5_gram20_checked : box30498_5_gram20.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box30498_5_gram20_run box30498_5_gram20_left_eq box30498_5_gram20_right_eq box30498_5_gram21_checked box30498_5_gram28_checked

def box30498_5_gram4 : Tree 12 := .split 1 0xa082 5 10 (59833064686868) box30498_5_gram5 box30498_5_gram20
theorem box30498_5_gram4_checked : box30498_5_gram4.checkToFrom row30498Orientation.signs (fun _ => false) box30498_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box30498_5_gram4_run box30498_5_gram4_left_eq box30498_5_gram4_right_eq box30498_5_gram5_checked box30498_5_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
