module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box02.Bounds

/-! # Gram checks for row 30498 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30498_2_gram11_run : box30498_2_gram10_left.bind (run row30498Orientation.signs 0 0x0) = box30498_2_gram10_left :=
  run_from_zero row30498Orientation.signs 0 box30498_2_gram10_left

private def box30498_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram10_left 0 0 2 10 (-63039195157743) false).map Grid.toRows)
private def box30498_2_gram11_left : Option (Grid 12) := box30498_2_gram11_leftRows.map Grid.ofRows
private theorem box30498_2_gram11_left_eq : splitChild? row30498Orientation.signs box30498_2_gram10_left 0 0 2 10 (-63039195157743) false = box30498_2_gram11_left := by decide +kernel

private def box30498_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram10_left 0 0 2 10 (-63039195157743) true).map Grid.toRows)
private def box30498_2_gram11_right : Option (Grid 12) := box30498_2_gram11_rightRows.map Grid.ofRows
private theorem box30498_2_gram11_right_eq : splitChild? row30498Orientation.signs box30498_2_gram10_left 0 0 2 10 (-63039195157743) true = box30498_2_gram11_right := by decide +kernel

private def box30498_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram11_left.bind (run row30498Orientation.signs 1 0xa082))).map Grid.toRows)
private def box30498_2_gram12_run0 : Option (Grid 12) := box30498_2_gram12_run0Rows.map Grid.ofRows
private theorem box30498_2_gram12_run0_eq : (box30498_2_gram11_left.bind (run row30498Orientation.signs 1 0xa082)) = box30498_2_gram12_run0 := by decide +kernel

private theorem box30498_2_gram12_run : box30498_2_gram11_left.bind (run row30498Orientation.signs 1 0xa082) = box30498_2_gram12_run0 :=
  box30498_2_gram12_run0_eq

private def box30498_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram12_run0 0 0 5 10 (58660024781109) false).map Grid.toRows)
private def box30498_2_gram12_left : Option (Grid 12) := box30498_2_gram12_leftRows.map Grid.ofRows
private theorem box30498_2_gram12_left_eq : splitChild? row30498Orientation.signs box30498_2_gram12_run0 0 0 5 10 (58660024781109) false = box30498_2_gram12_left := by decide +kernel

private def box30498_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram12_run0 0 0 5 10 (58660024781109) true).map Grid.toRows)
private def box30498_2_gram12_right : Option (Grid 12) := box30498_2_gram12_rightRows.map Grid.ofRows
private theorem box30498_2_gram12_right_eq : splitChild? row30498Orientation.signs box30498_2_gram12_run0 0 0 5 10 (58660024781109) true = box30498_2_gram12_right := by decide +kernel

private theorem box30498_2_gram13_run : box30498_2_gram12_left.bind (run row30498Orientation.signs 0 0x0) = box30498_2_gram12_left :=
  run_from_zero row30498Orientation.signs 0 box30498_2_gram12_left

private def box30498_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram12_left 0 0 2 10 (-86682027774671) false).map Grid.toRows)
private def box30498_2_gram13_left : Option (Grid 12) := box30498_2_gram13_leftRows.map Grid.ofRows
private theorem box30498_2_gram13_left_eq : splitChild? row30498Orientation.signs box30498_2_gram12_left 0 0 2 10 (-86682027774671) false = box30498_2_gram13_left := by decide +kernel

private def box30498_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram12_left 0 0 2 10 (-86682027774671) true).map Grid.toRows)
private def box30498_2_gram13_right : Option (Grid 12) := box30498_2_gram13_rightRows.map Grid.ofRows
private theorem box30498_2_gram13_right_eq : splitChild? row30498Orientation.signs box30498_2_gram12_left 0 0 2 10 (-86682027774671) true = box30498_2_gram13_right := by decide +kernel

private def box30498_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram13_left.bind (run row30498Orientation.signs 9 0x756265a270a2a07265a770a676a2a082a072))).map Grid.toRows)
private def box30498_2_gram14_run0 : Option (Grid 12) := box30498_2_gram14_run0Rows.map Grid.ofRows
private theorem box30498_2_gram14_run0_eq : (box30498_2_gram13_left.bind (run row30498Orientation.signs 9 0x756265a270a2a07265a770a676a2a082a072)) = box30498_2_gram14_run0 := by decide +kernel

private theorem box30498_2_gram14_run : box30498_2_gram13_left.bind (run row30498Orientation.signs 9 0x756265a270a2a07265a770a676a2a082a072) = box30498_2_gram14_run0 :=
  box30498_2_gram14_run0_eq

private def box30498_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram14_run0 0 0 5 10 (37206777352497) false).map Grid.toRows)
private def box30498_2_gram14_left : Option (Grid 12) := box30498_2_gram14_leftRows.map Grid.ofRows
private theorem box30498_2_gram14_left_eq : splitChild? row30498Orientation.signs box30498_2_gram14_run0 0 0 5 10 (37206777352497) false = box30498_2_gram14_left := by decide +kernel

private def box30498_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram14_run0 0 0 5 10 (37206777352497) true).map Grid.toRows)
private def box30498_2_gram14_right : Option (Grid 12) := box30498_2_gram14_rightRows.map Grid.ofRows
private theorem box30498_2_gram14_right_eq : splitChild? row30498Orientation.signs box30498_2_gram14_run0 0 0 5 10 (37206777352497) true = box30498_2_gram14_right := by decide +kernel

private def box30498_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram14_left.bind (run row30498Orientation.signs 32 0x96b5957496727562547165b995b692a674a571a5a975a9749574927496b196715471421096b574a592a542a540a595749174a1546152547142a774a571a521a5a15454717120a152215054a850a865a2))).map Grid.toRows)
private def box30498_2_gram15_run0 : Option (Grid 12) := box30498_2_gram15_run0Rows.map Grid.ofRows
private theorem box30498_2_gram15_run0_eq : (box30498_2_gram14_left.bind (run row30498Orientation.signs 32 0x96b5957496727562547165b995b692a674a571a5a975a9749574927496b196715471421096b574a592a542a540a595749174a1546152547142a774a571a521a5a15454717120a152215054a850a865a2)) = box30498_2_gram15_run0 := by decide +kernel

private def box30498_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram15_run0.bind (run row30498Orientation.signs 8 0x96b5957496727562547165b995b692a6))).map Grid.toRows)
private def box30498_2_gram15_run32 : Option (Grid 12) := box30498_2_gram15_run32Rows.map Grid.ofRows
private theorem box30498_2_gram15_run32_eq : (box30498_2_gram15_run0.bind (run row30498Orientation.signs 8 0x96b5957496727562547165b995b692a6)) = box30498_2_gram15_run32 := by decide +kernel

private theorem box30498_2_gram15_run : box30498_2_gram14_left.bind (run row30498Orientation.signs 40 0x96b5957496727562547165b995b692a674a571a5a975a9749574927496b196715471421096b574a592a542a540a595749174a1546152547142a774a571a521a5a15454717120a152215054a850a865a2) = box30498_2_gram15_run32 :=
  run_from_eq row30498Orientation.signs 32 8 0x96b5957496727562547165b995b692a674a571a5a975a9749574927496b196715471421096b574a592a542a540a595749174a1546152547142a774a571a521a5a15454717120a152215054a850a865a2 box30498_2_gram15_run0_eq (box30498_2_gram15_run32_eq)

def box30498_2_gram15 : Tree 12 := .close 40 0x96b5957496727562547165b995b692a674a571a5a975a9749574927496b196715471421096b574a592a542a540a595749174a1546152547142a774a571a521a5a15454717120a152215054a850a865a2
private theorem box30498_2_gram15_checked : box30498_2_gram15.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box30498_2_gram15_run (by decide +kernel)

private def box30498_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram14_right.bind (run row30498Orientation.signs 7 0xa082b7627562b7a5b2a582a565a2))).map Grid.toRows)
private def box30498_2_gram16_run0 : Option (Grid 12) := box30498_2_gram16_run0Rows.map Grid.ofRows
private theorem box30498_2_gram16_run0_eq : (box30498_2_gram14_right.bind (run row30498Orientation.signs 7 0xa082b7627562b7a5b2a582a565a2)) = box30498_2_gram16_run0 := by decide +kernel

private theorem box30498_2_gram16_run : box30498_2_gram14_right.bind (run row30498Orientation.signs 7 0xa082b7627562b7a5b2a582a565a2) = box30498_2_gram16_run0 :=
  box30498_2_gram16_run0_eq

private def box30498_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram16_run0 0 0 2 10 (-98503444083135) false).map Grid.toRows)
private def box30498_2_gram16_left : Option (Grid 12) := box30498_2_gram16_leftRows.map Grid.ofRows
private theorem box30498_2_gram16_left_eq : splitChild? row30498Orientation.signs box30498_2_gram16_run0 0 0 2 10 (-98503444083135) false = box30498_2_gram16_left := by decide +kernel

private def box30498_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram16_run0 0 0 2 10 (-98503444083135) true).map Grid.toRows)
private def box30498_2_gram16_right : Option (Grid 12) := box30498_2_gram16_rightRows.map Grid.ofRows
private theorem box30498_2_gram16_right_eq : splitChild? row30498Orientation.signs box30498_2_gram16_run0 0 0 2 10 (-98503444083135) true = box30498_2_gram16_right := by decide +kernel

private def box30498_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram16_left.bind (run row30498Orientation.signs 17 0xa0545471405171205497217571b4712095b7b497b76576a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_2_gram17_run0 : Option (Grid 12) := box30498_2_gram17_run0Rows.map Grid.ofRows
private theorem box30498_2_gram17_run0_eq : (box30498_2_gram16_left.bind (run row30498Orientation.signs 17 0xa0545471405171205497217571b4712095b7b497b76576a265a270a250a2a082a072)) = box30498_2_gram17_run0 := by decide +kernel

private theorem box30498_2_gram17_run : box30498_2_gram16_left.bind (run row30498Orientation.signs 17 0xa0545471405171205497217571b4712095b7b497b76576a265a270a250a2a082a072) = box30498_2_gram17_run0 :=
  box30498_2_gram17_run0_eq

def box30498_2_gram17 : Tree 12 := .close 17 0xa0545471405171205497217571b4712095b7b497b76576a265a270a250a2a082a072
private theorem box30498_2_gram17_checked : box30498_2_gram17.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box30498_2_gram17_run (by decide +kernel)

private def box30498_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram16_right.bind (run row30498Orientation.signs 18 0xa9545471a541712095b75497a975b76570a27562a152215095b7b76576a265a250a2a072))).map Grid.toRows)
private def box30498_2_gram18_run0 : Option (Grid 12) := box30498_2_gram18_run0Rows.map Grid.ofRows
private theorem box30498_2_gram18_run0_eq : (box30498_2_gram16_right.bind (run row30498Orientation.signs 18 0xa9545471a541712095b75497a975b76570a27562a152215095b7b76576a265a250a2a072)) = box30498_2_gram18_run0 := by decide +kernel

private theorem box30498_2_gram18_run : box30498_2_gram16_right.bind (run row30498Orientation.signs 18 0xa9545471a541712095b75497a975b76570a27562a152215095b7b76576a265a250a2a072) = box30498_2_gram18_run0 :=
  box30498_2_gram18_run0_eq

def box30498_2_gram18 : Tree 12 := .close 18 0xa9545471a541712095b75497a975b76570a27562a152215095b7b76576a265a250a2a072
private theorem box30498_2_gram18_checked : box30498_2_gram18.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box30498_2_gram18_run (by decide +kernel)

def box30498_2_gram16 : Tree 12 := .split 7 0xa082b7627562b7a5b2a582a565a2 2 10 (-98503444083135) box30498_2_gram17 box30498_2_gram18
private theorem box30498_2_gram16_checked : box30498_2_gram16.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box30498_2_gram16_run box30498_2_gram16_left_eq box30498_2_gram16_right_eq box30498_2_gram17_checked box30498_2_gram18_checked

def box30498_2_gram14 : Tree 12 := .split 9 0x756265a270a2a07265a770a676a2a082a072 5 10 (37206777352497) box30498_2_gram15 box30498_2_gram16
private theorem box30498_2_gram14_checked : box30498_2_gram14.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box30498_2_gram14_run box30498_2_gram14_left_eq box30498_2_gram14_right_eq box30498_2_gram15_checked box30498_2_gram16_checked

private def box30498_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram13_right.bind (run row30498Orientation.signs 5 0x215065a776a250a2a062))).map Grid.toRows)
private def box30498_2_gram19_run0 : Option (Grid 12) := box30498_2_gram19_run0Rows.map Grid.ofRows
private theorem box30498_2_gram19_run0_eq : (box30498_2_gram13_right.bind (run row30498Orientation.signs 5 0x215065a776a250a2a062)) = box30498_2_gram19_run0 := by decide +kernel

private theorem box30498_2_gram19_run : box30498_2_gram13_right.bind (run row30498Orientation.signs 5 0x215065a776a250a2a062) = box30498_2_gram19_run0 :=
  box30498_2_gram19_run0_eq

private def box30498_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram19_run0 0 0 5 10 (37206777352497) false).map Grid.toRows)
private def box30498_2_gram19_left : Option (Grid 12) := box30498_2_gram19_leftRows.map Grid.ofRows
private theorem box30498_2_gram19_left_eq : splitChild? row30498Orientation.signs box30498_2_gram19_run0 0 0 5 10 (37206777352497) false = box30498_2_gram19_left := by decide +kernel

private def box30498_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram19_run0 0 0 5 10 (37206777352497) true).map Grid.toRows)
private def box30498_2_gram19_right : Option (Grid 12) := box30498_2_gram19_rightRows.map Grid.ofRows
private theorem box30498_2_gram19_right_eq : splitChild? row30498Orientation.signs box30498_2_gram19_run0 0 0 5 10 (37206777352497) true = box30498_2_gram19_right := by decide +kernel

private def box30498_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram19_left.bind (run row30498Orientation.signs 25 0x6152421042a521a540a5a15454717120421074a521a540a5a15470a2a082a072b76254a1b2a582a570a5a15465a250a2a152))).map Grid.toRows)
private def box30498_2_gram20_run0 : Option (Grid 12) := box30498_2_gram20_run0Rows.map Grid.ofRows
private theorem box30498_2_gram20_run0_eq : (box30498_2_gram19_left.bind (run row30498Orientation.signs 25 0x6152421042a521a540a5a15454717120421074a521a540a5a15470a2a082a072b76254a1b2a582a570a5a15465a250a2a152)) = box30498_2_gram20_run0 := by decide +kernel

private theorem box30498_2_gram20_run : box30498_2_gram19_left.bind (run row30498Orientation.signs 25 0x6152421042a521a540a5a15454717120421074a521a540a5a15470a2a082a072b76254a1b2a582a570a5a15465a250a2a152) = box30498_2_gram20_run0 :=
  box30498_2_gram20_run0_eq

private def box30498_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram20_run0 0 0 2 10 (-74860611466207) false).map Grid.toRows)
private def box30498_2_gram20_left : Option (Grid 12) := box30498_2_gram20_leftRows.map Grid.ofRows
private theorem box30498_2_gram20_left_eq : splitChild? row30498Orientation.signs box30498_2_gram20_run0 0 0 2 10 (-74860611466207) false = box30498_2_gram20_left := by decide +kernel

private def box30498_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram20_run0 0 0 2 10 (-74860611466207) true).map Grid.toRows)
private def box30498_2_gram20_right : Option (Grid 12) := box30498_2_gram20_rightRows.map Grid.ofRows
private theorem box30498_2_gram20_right_eq : splitChild? row30498Orientation.signs box30498_2_gram20_run0 0 0 2 10 (-74860611466207) true = box30498_2_gram20_right := by decide +kernel

private def box30498_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram20_left.bind (run row30498Orientation.signs 19 0xb497b7a674a5ba75b475b7947562ba52b4715471b761712074a5b26576a275a265a270a2a082))).map Grid.toRows)
private def box30498_2_gram21_run0 : Option (Grid 12) := box30498_2_gram21_run0Rows.map Grid.ofRows
private theorem box30498_2_gram21_run0_eq : (box30498_2_gram20_left.bind (run row30498Orientation.signs 19 0xb497b7a674a5ba75b475b7947562ba52b4715471b761712074a5b26576a275a265a270a2a082)) = box30498_2_gram21_run0 := by decide +kernel

private theorem box30498_2_gram21_run : box30498_2_gram20_left.bind (run row30498Orientation.signs 19 0xb497b7a674a5ba75b475b7947562ba52b4715471b761712074a5b26576a275a265a270a2a082) = box30498_2_gram21_run0 :=
  box30498_2_gram21_run0_eq

def box30498_2_gram21 : Tree 12 := .close 19 0xb497b7a674a5ba75b475b7947562ba52b4715471b761712074a5b26576a275a265a270a2a082
private theorem box30498_2_gram21_checked : box30498_2_gram21.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box30498_2_gram21_run (by decide +kernel)

private def box30498_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram20_right.bind (run row30498Orientation.signs 29 0x54b995b7b497b7a674a5ba75b475b794957454a27562ba52b471b7617120421074a521a540a5b265a154a05476a275a265a254a270a250a2a072))).map Grid.toRows)
private def box30498_2_gram22_run0 : Option (Grid 12) := box30498_2_gram22_run0Rows.map Grid.ofRows
private theorem box30498_2_gram22_run0_eq : (box30498_2_gram20_right.bind (run row30498Orientation.signs 29 0x54b995b7b497b7a674a5ba75b475b794957454a27562ba52b471b7617120421074a521a540a5b265a154a05476a275a265a254a270a250a2a072)) = box30498_2_gram22_run0 := by decide +kernel

private theorem box30498_2_gram22_run : box30498_2_gram20_right.bind (run row30498Orientation.signs 29 0x54b995b7b497b7a674a5ba75b475b794957454a27562ba52b471b7617120421074a521a540a5b265a154a05476a275a265a254a270a250a2a072) = box30498_2_gram22_run0 :=
  box30498_2_gram22_run0_eq

def box30498_2_gram22 : Tree 12 := .close 29 0x54b995b7b497b7a674a5ba75b475b794957454a27562ba52b471b7617120421074a521a540a5b265a154a05476a275a265a254a270a250a2a072
private theorem box30498_2_gram22_checked : box30498_2_gram22.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box30498_2_gram22_run (by decide +kernel)

def box30498_2_gram20 : Tree 12 := .split 25 0x6152421042a521a540a5a15454717120421074a521a540a5a15470a2a082a072b76254a1b2a582a570a5a15465a250a2a152 2 10 (-74860611466207) box30498_2_gram21 box30498_2_gram22
private theorem box30498_2_gram20_checked : box30498_2_gram20.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box30498_2_gram20_run box30498_2_gram20_left_eq box30498_2_gram20_right_eq box30498_2_gram21_checked box30498_2_gram22_checked

private def box30498_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram19_right.bind (run row30498Orientation.signs 7 0x70a550a2a07254a170a575a2a152))).map Grid.toRows)
private def box30498_2_gram23_run0 : Option (Grid 12) := box30498_2_gram23_run0Rows.map Grid.ofRows
private theorem box30498_2_gram23_run0_eq : (box30498_2_gram19_right.bind (run row30498Orientation.signs 7 0x70a550a2a07254a170a575a2a152)) = box30498_2_gram23_run0 := by decide +kernel

private theorem box30498_2_gram23_run : box30498_2_gram19_right.bind (run row30498Orientation.signs 7 0x70a550a2a07254a170a575a2a152) = box30498_2_gram23_run0 :=
  box30498_2_gram23_run0_eq

private def box30498_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram23_run0 0 0 2 10 (-74860611466207) false).map Grid.toRows)
private def box30498_2_gram23_left : Option (Grid 12) := box30498_2_gram23_leftRows.map Grid.ofRows
private theorem box30498_2_gram23_left_eq : splitChild? row30498Orientation.signs box30498_2_gram23_run0 0 0 2 10 (-74860611466207) false = box30498_2_gram23_left := by decide +kernel

private def box30498_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram23_run0 0 0 2 10 (-74860611466207) true).map Grid.toRows)
private def box30498_2_gram23_right : Option (Grid 12) := box30498_2_gram23_rightRows.map Grid.ofRows
private theorem box30498_2_gram23_right_eq : splitChild? row30498Orientation.signs box30498_2_gram23_run0 0 0 2 10 (-74860611466207) true = box30498_2_gram23_right := by decide +kernel

private def box30498_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram23_left.bind (run row30498Orientation.signs 24 0xb794b754b4715471b7617120b49774a521a5b765a154b76275626152547121507120b26576a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_2_gram24_run0 : Option (Grid 12) := box30498_2_gram24_run0Rows.map Grid.ofRows
private theorem box30498_2_gram24_run0_eq : (box30498_2_gram23_left.bind (run row30498Orientation.signs 24 0xb794b754b4715471b7617120b49774a521a5b765a154b76275626152547121507120b26576a275a265a270a250a2a082)) = box30498_2_gram24_run0 := by decide +kernel

private theorem box30498_2_gram24_run : box30498_2_gram23_left.bind (run row30498Orientation.signs 24 0xb794b754b4715471b7617120b49774a521a5b765a154b76275626152547121507120b26576a275a265a270a250a2a082) = box30498_2_gram24_run0 :=
  box30498_2_gram24_run0_eq

def box30498_2_gram24 : Tree 12 := .close 24 0xb794b754b4715471b7617120b49774a521a5b765a154b76275626152547121507120b26576a275a265a270a250a2a082
private theorem box30498_2_gram24_checked : box30498_2_gram24.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box30498_2_gram24_run (by decide +kernel)

private def box30498_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram23_right.bind (run row30498Orientation.signs 29 0xa54154b7b497b795b7949574b4715471b761712095b774a521a5b765a154b7627562a1526152547121507120b26576a275a265a270a250a2a072))).map Grid.toRows)
private def box30498_2_gram25_run0 : Option (Grid 12) := box30498_2_gram25_run0Rows.map Grid.ofRows
private theorem box30498_2_gram25_run0_eq : (box30498_2_gram23_right.bind (run row30498Orientation.signs 29 0xa54154b7b497b795b7949574b4715471b761712095b774a521a5b765a154b7627562a1526152547121507120b26576a275a265a270a250a2a072)) = box30498_2_gram25_run0 := by decide +kernel

private theorem box30498_2_gram25_run : box30498_2_gram23_right.bind (run row30498Orientation.signs 29 0xa54154b7b497b795b7949574b4715471b761712095b774a521a5b765a154b7627562a1526152547121507120b26576a275a265a270a250a2a072) = box30498_2_gram25_run0 :=
  box30498_2_gram25_run0_eq

def box30498_2_gram25 : Tree 12 := .close 29 0xa54154b7b497b795b7949574b4715471b761712095b774a521a5b765a154b7627562a1526152547121507120b26576a275a265a270a250a2a072
private theorem box30498_2_gram25_checked : box30498_2_gram25.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box30498_2_gram25_run (by decide +kernel)

def box30498_2_gram23 : Tree 12 := .split 7 0x70a550a2a07254a170a575a2a152 2 10 (-74860611466207) box30498_2_gram24 box30498_2_gram25
private theorem box30498_2_gram23_checked : box30498_2_gram23.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box30498_2_gram23_run box30498_2_gram23_left_eq box30498_2_gram23_right_eq box30498_2_gram24_checked box30498_2_gram25_checked

def box30498_2_gram19 : Tree 12 := .split 5 0x215065a776a250a2a062 5 10 (37206777352497) box30498_2_gram20 box30498_2_gram23
private theorem box30498_2_gram19_checked : box30498_2_gram19.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box30498_2_gram19_run box30498_2_gram19_left_eq box30498_2_gram19_right_eq box30498_2_gram20_checked box30498_2_gram23_checked

def box30498_2_gram13 : Tree 12 := .split 0 0x0 2 10 (-86682027774671) box30498_2_gram14 box30498_2_gram19
private theorem box30498_2_gram13_checked : box30498_2_gram13.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box30498_2_gram13_run box30498_2_gram13_left_eq box30498_2_gram13_right_eq box30498_2_gram14_checked box30498_2_gram19_checked

private theorem box30498_2_gram26_run : box30498_2_gram12_right.bind (run row30498Orientation.signs 0 0x0) = box30498_2_gram12_right :=
  run_from_zero row30498Orientation.signs 0 box30498_2_gram12_right

private def box30498_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram12_right 0 0 2 10 (-86682027774671) false).map Grid.toRows)
private def box30498_2_gram26_left : Option (Grid 12) := box30498_2_gram26_leftRows.map Grid.ofRows
private theorem box30498_2_gram26_left_eq : splitChild? row30498Orientation.signs box30498_2_gram12_right 0 0 2 10 (-86682027774671) false = box30498_2_gram26_left := by decide +kernel

private def box30498_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram12_right 0 0 2 10 (-86682027774671) true).map Grid.toRows)
private def box30498_2_gram26_right : Option (Grid 12) := box30498_2_gram26_rightRows.map Grid.ofRows
private theorem box30498_2_gram26_right_eq : splitChild? row30498Orientation.signs box30498_2_gram12_right 0 0 2 10 (-86682027774671) true = box30498_2_gram26_right := by decide +kernel

private def box30498_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram26_left.bind (run row30498Orientation.signs 6 0xa072607270a676a2a082a072))).map Grid.toRows)
private def box30498_2_gram27_run0 : Option (Grid 12) := box30498_2_gram27_run0Rows.map Grid.ofRows
private theorem box30498_2_gram27_run0_eq : (box30498_2_gram26_left.bind (run row30498Orientation.signs 6 0xa072607270a676a2a082a072)) = box30498_2_gram27_run0 := by decide +kernel

private theorem box30498_2_gram27_run : box30498_2_gram26_left.bind (run row30498Orientation.signs 6 0xa072607270a676a2a082a072) = box30498_2_gram27_run0 :=
  box30498_2_gram27_run0_eq

private def box30498_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram27_run0 0 0 5 10 (80113272209721) false).map Grid.toRows)
private def box30498_2_gram27_left : Option (Grid 12) := box30498_2_gram27_leftRows.map Grid.ofRows
private theorem box30498_2_gram27_left_eq : splitChild? row30498Orientation.signs box30498_2_gram27_run0 0 0 5 10 (80113272209721) false = box30498_2_gram27_left := by decide +kernel

private def box30498_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram27_run0 0 0 5 10 (80113272209721) true).map Grid.toRows)
private def box30498_2_gram27_right : Option (Grid 12) := box30498_2_gram27_rightRows.map Grid.ofRows
private theorem box30498_2_gram27_right_eq : splitChild? row30498Orientation.signs box30498_2_gram27_run0 0 0 5 10 (80113272209721) true = box30498_2_gram27_right := by decide +kernel

private def box30498_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram27_left.bind (run row30498Orientation.signs 5 0x65a0b76250a8b7a5b2a5))).map Grid.toRows)
private def box30498_2_gram28_run0 : Option (Grid 12) := box30498_2_gram28_run0Rows.map Grid.ofRows
private theorem box30498_2_gram28_run0_eq : (box30498_2_gram27_left.bind (run row30498Orientation.signs 5 0x65a0b76250a8b7a5b2a5)) = box30498_2_gram28_run0 := by decide +kernel

private theorem box30498_2_gram28_run : box30498_2_gram27_left.bind (run row30498Orientation.signs 5 0x65a0b76250a8b7a5b2a5) = box30498_2_gram28_run0 :=
  box30498_2_gram28_run0_eq

private def box30498_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram28_run0 0 0 2 10 (-98503444083135) false).map Grid.toRows)
private def box30498_2_gram28_left : Option (Grid 12) := box30498_2_gram28_leftRows.map Grid.ofRows
private theorem box30498_2_gram28_left_eq : splitChild? row30498Orientation.signs box30498_2_gram28_run0 0 0 2 10 (-98503444083135) false = box30498_2_gram28_left := by decide +kernel

private def box30498_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram28_run0 0 0 2 10 (-98503444083135) true).map Grid.toRows)
private def box30498_2_gram28_right : Option (Grid 12) := box30498_2_gram28_rightRows.map Grid.ofRows
private theorem box30498_2_gram28_right_eq : splitChild? row30498Orientation.signs box30498_2_gram28_run0 0 0 2 10 (-98503444083135) true = box30498_2_gram28_right := by decide +kernel

private def box30498_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram28_left.bind (run row30498Orientation.signs 24 0x50a440515041541040bab4975497b0a5ba62b7627562b052405195b754b7b497b2a5b76576a275a265a250a2a082a072))).map Grid.toRows)
private def box30498_2_gram29_run0 : Option (Grid 12) := box30498_2_gram29_run0Rows.map Grid.ofRows
private theorem box30498_2_gram29_run0_eq : (box30498_2_gram28_left.bind (run row30498Orientation.signs 24 0x50a440515041541040bab4975497b0a5ba62b7627562b052405195b754b7b497b2a5b76576a275a265a250a2a082a072)) = box30498_2_gram29_run0 := by decide +kernel

private theorem box30498_2_gram29_run : box30498_2_gram28_left.bind (run row30498Orientation.signs 24 0x50a440515041541040bab4975497b0a5ba62b7627562b052405195b754b7b497b2a5b76576a275a265a250a2a082a072) = box30498_2_gram29_run0 :=
  box30498_2_gram29_run0_eq

def box30498_2_gram29 : Tree 12 := .close 24 0x50a440515041541040bab4975497b0a5ba62b7627562b052405195b754b7b497b2a5b76576a275a265a250a2a082a072
private theorem box30498_2_gram29_checked : box30498_2_gram29.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box30498_2_gram29_run (by decide +kernel)

private def box30498_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram28_right.bind (run row30498Orientation.signs 20 0x54a0541040a550a440515041549740a54075756295b754b7b497b76576a275a265a270a250a2a072))).map Grid.toRows)
private def box30498_2_gram30_run0 : Option (Grid 12) := box30498_2_gram30_run0Rows.map Grid.ofRows
private theorem box30498_2_gram30_run0_eq : (box30498_2_gram28_right.bind (run row30498Orientation.signs 20 0x54a0541040a550a440515041549740a54075756295b754b7b497b76576a275a265a270a250a2a072)) = box30498_2_gram30_run0 := by decide +kernel

private theorem box30498_2_gram30_run : box30498_2_gram28_right.bind (run row30498Orientation.signs 20 0x54a0541040a550a440515041549740a54075756295b754b7b497b76576a275a265a270a250a2a072) = box30498_2_gram30_run0 :=
  box30498_2_gram30_run0_eq

def box30498_2_gram30 : Tree 12 := .close 20 0x54a0541040a550a440515041549740a54075756295b754b7b497b76576a275a265a270a250a2a072
private theorem box30498_2_gram30_checked : box30498_2_gram30.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box30498_2_gram30_run (by decide +kernel)

def box30498_2_gram28 : Tree 12 := .split 5 0x65a0b76250a8b7a5b2a5 2 10 (-98503444083135) box30498_2_gram29 box30498_2_gram30
private theorem box30498_2_gram28_checked : box30498_2_gram28.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram27_left = true :=
  Tree.checkToFrom_split_eq box30498_2_gram28_run box30498_2_gram28_left_eq box30498_2_gram28_right_eq box30498_2_gram29_checked box30498_2_gram30_checked

private def box30498_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram27_right.bind (run row30498Orientation.signs 19 0x504140bab052504140bab05240515041549740ba95b7b497ba62b762b05250a8b7a5b2a550a2))).map Grid.toRows)
private def box30498_2_gram31_run0 : Option (Grid 12) := box30498_2_gram31_run0Rows.map Grid.ofRows
private theorem box30498_2_gram31_run0_eq : (box30498_2_gram27_right.bind (run row30498Orientation.signs 19 0x504140bab052504140bab05240515041549740ba95b7b497ba62b762b05250a8b7a5b2a550a2)) = box30498_2_gram31_run0 := by decide +kernel

private theorem box30498_2_gram31_run : box30498_2_gram27_right.bind (run row30498Orientation.signs 19 0x504140bab052504140bab05240515041549740ba95b7b497ba62b762b05250a8b7a5b2a550a2) = box30498_2_gram31_run0 :=
  box30498_2_gram31_run0_eq

private def box30498_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram31_run0 0 0 2 10 (-98503444083135) false).map Grid.toRows)
private def box30498_2_gram31_left : Option (Grid 12) := box30498_2_gram31_leftRows.map Grid.ofRows
private theorem box30498_2_gram31_left_eq : splitChild? row30498Orientation.signs box30498_2_gram31_run0 0 0 2 10 (-98503444083135) false = box30498_2_gram31_left := by decide +kernel

private def box30498_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram31_run0 0 0 2 10 (-98503444083135) true).map Grid.toRows)
private def box30498_2_gram31_right : Option (Grid 12) := box30498_2_gram31_rightRows.map Grid.ofRows
private theorem box30498_2_gram31_right_eq : splitChild? row30498Orientation.signs box30498_2_gram31_run0 0 0 2 10 (-98503444083135) true = box30498_2_gram31_right := by decide +kernel

private def box30498_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram31_left.bind (run row30498Orientation.signs 15 0x60a4a0546072405150416450541040bab0a576a265a250a2a082a072ba62))).map Grid.toRows)
private def box30498_2_gram32_run0 : Option (Grid 12) := box30498_2_gram32_run0Rows.map Grid.ofRows
private theorem box30498_2_gram32_run0_eq : (box30498_2_gram31_left.bind (run row30498Orientation.signs 15 0x60a4a0546072405150416450541040bab0a576a265a250a2a082a072ba62)) = box30498_2_gram32_run0 := by decide +kernel

private theorem box30498_2_gram32_run : box30498_2_gram31_left.bind (run row30498Orientation.signs 15 0x60a4a0546072405150416450541040bab0a576a265a250a2a082a072ba62) = box30498_2_gram32_run0 :=
  box30498_2_gram32_run0_eq

def box30498_2_gram32 : Tree 12 := .close 15 0x60a4a0546072405150416450541040bab0a576a265a250a2a082a072ba62
private theorem box30498_2_gram32_checked : box30498_2_gram32.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box30498_2_gram32_run (by decide +kernel)

private def box30498_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram31_right.bind (run row30498Orientation.signs 20 0xb4a0ba60ba40b497b0a5a0b450a46072b762b05240515041541040ba549776a275a250a2a072ba62))).map Grid.toRows)
private def box30498_2_gram33_run0 : Option (Grid 12) := box30498_2_gram33_run0Rows.map Grid.ofRows
private theorem box30498_2_gram33_run0_eq : (box30498_2_gram31_right.bind (run row30498Orientation.signs 20 0xb4a0ba60ba40b497b0a5a0b450a46072b762b05240515041541040ba549776a275a250a2a072ba62)) = box30498_2_gram33_run0 := by decide +kernel

private theorem box30498_2_gram33_run : box30498_2_gram31_right.bind (run row30498Orientation.signs 20 0xb4a0ba60ba40b497b0a5a0b450a46072b762b05240515041541040ba549776a275a250a2a072ba62) = box30498_2_gram33_run0 :=
  box30498_2_gram33_run0_eq

def box30498_2_gram33 : Tree 12 := .close 20 0xb4a0ba60ba40b497b0a5a0b450a46072b762b05240515041541040ba549776a275a250a2a072ba62
private theorem box30498_2_gram33_checked : box30498_2_gram33.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box30498_2_gram33_run (by decide +kernel)

def box30498_2_gram31 : Tree 12 := .split 19 0x504140bab052504140bab05240515041549740ba95b7b497ba62b762b05250a8b7a5b2a550a2 2 10 (-98503444083135) box30498_2_gram32 box30498_2_gram33
private theorem box30498_2_gram31_checked : box30498_2_gram31.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram27_right = true :=
  Tree.checkToFrom_split_eq box30498_2_gram31_run box30498_2_gram31_left_eq box30498_2_gram31_right_eq box30498_2_gram32_checked box30498_2_gram33_checked

def box30498_2_gram27 : Tree 12 := .split 6 0xa072607270a676a2a082a072 5 10 (80113272209721) box30498_2_gram28 box30498_2_gram31
private theorem box30498_2_gram27_checked : box30498_2_gram27.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box30498_2_gram27_run box30498_2_gram27_left_eq box30498_2_gram27_right_eq box30498_2_gram28_checked box30498_2_gram31_checked

private def box30498_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram26_right.bind (run row30498Orientation.signs 3 0xa072876276a2))).map Grid.toRows)
private def box30498_2_gram34_run0 : Option (Grid 12) := box30498_2_gram34_run0Rows.map Grid.ofRows
private theorem box30498_2_gram34_run0_eq : (box30498_2_gram26_right.bind (run row30498Orientation.signs 3 0xa072876276a2)) = box30498_2_gram34_run0 := by decide +kernel

private theorem box30498_2_gram34_run : box30498_2_gram26_right.bind (run row30498Orientation.signs 3 0xa072876276a2) = box30498_2_gram34_run0 :=
  box30498_2_gram34_run0_eq

private def box30498_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram34_run0 0 0 5 10 (80113272209721) false).map Grid.toRows)
private def box30498_2_gram34_left : Option (Grid 12) := box30498_2_gram34_leftRows.map Grid.ofRows
private theorem box30498_2_gram34_left_eq : splitChild? row30498Orientation.signs box30498_2_gram34_run0 0 0 5 10 (80113272209721) false = box30498_2_gram34_left := by decide +kernel

private def box30498_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram34_run0 0 0 5 10 (80113272209721) true).map Grid.toRows)
private def box30498_2_gram34_right : Option (Grid 12) := box30498_2_gram34_rightRows.map Grid.ofRows
private theorem box30498_2_gram34_right_eq : splitChild? row30498Orientation.signs box30498_2_gram34_run0 0 0 5 10 (80113272209721) true = box30498_2_gram34_right := by decide +kernel

private def box30498_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram34_left.bind (run row30498Orientation.signs 5 0x70a6b76265a7b7a5b2a5))).map Grid.toRows)
private def box30498_2_gram35_run0 : Option (Grid 12) := box30498_2_gram35_run0Rows.map Grid.ofRows
private theorem box30498_2_gram35_run0_eq : (box30498_2_gram34_left.bind (run row30498Orientation.signs 5 0x70a6b76265a7b7a5b2a5)) = box30498_2_gram35_run0 := by decide +kernel

private theorem box30498_2_gram35_run : box30498_2_gram34_left.bind (run row30498Orientation.signs 5 0x70a6b76265a7b7a5b2a5) = box30498_2_gram35_run0 :=
  box30498_2_gram35_run0_eq

private def box30498_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram35_run0 0 0 2 10 (-74860611466207) false).map Grid.toRows)
private def box30498_2_gram35_left : Option (Grid 12) := box30498_2_gram35_leftRows.map Grid.ofRows
private theorem box30498_2_gram35_left_eq : splitChild? row30498Orientation.signs box30498_2_gram35_run0 0 0 2 10 (-74860611466207) false = box30498_2_gram35_left := by decide +kernel

private def box30498_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram35_run0 0 0 2 10 (-74860611466207) true).map Grid.toRows)
private def box30498_2_gram35_right : Option (Grid 12) := box30498_2_gram35_rightRows.map Grid.ofRows
private theorem box30498_2_gram35_right_eq : splitChild? row30498Orientation.signs box30498_2_gram35_run0 0 0 2 10 (-74860611466207) true = box30498_2_gram35_right := by decide +kernel

private def box30498_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram35_left.bind (run row30498Orientation.signs 32 0xa19591a4a194a954a15254717120a1759175217571b471949174a975917591a4a120712095b7b497a975b475b7657562215095b7b76576a275a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_2_gram36_run0 : Option (Grid 12) := box30498_2_gram36_run0Rows.map Grid.ofRows
private theorem box30498_2_gram36_run0_eq : (box30498_2_gram35_left.bind (run row30498Orientation.signs 32 0xa19591a4a194a954a15254717120a1759175217571b471949174a975917591a4a120712095b7b497a975b475b7657562215095b7b76576a275a265a270a250a2a082a072)) = box30498_2_gram36_run0 := by decide +kernel

private def box30498_2_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram36_run0.bind (run row30498Orientation.signs 2 0xa19591a4))).map Grid.toRows)
private def box30498_2_gram36_run32 : Option (Grid 12) := box30498_2_gram36_run32Rows.map Grid.ofRows
private theorem box30498_2_gram36_run32_eq : (box30498_2_gram36_run0.bind (run row30498Orientation.signs 2 0xa19591a4)) = box30498_2_gram36_run32 := by decide +kernel

private theorem box30498_2_gram36_run : box30498_2_gram35_left.bind (run row30498Orientation.signs 34 0xa19591a4a194a954a15254717120a1759175217571b471949174a975917591a4a120712095b7b497a975b475b7657562215095b7b76576a275a265a270a250a2a082a072) = box30498_2_gram36_run32 :=
  run_from_eq row30498Orientation.signs 32 2 0xa19591a4a194a954a15254717120a1759175217571b471949174a975917591a4a120712095b7b497a975b475b7657562215095b7b76576a275a265a270a250a2a082a072 box30498_2_gram36_run0_eq (box30498_2_gram36_run32_eq)

def box30498_2_gram36 : Tree 12 := .close 34 0xa19591a4a194a954a15254717120a1759175217571b471949174a975917591a4a120712095b7b497a975b475b7657562215095b7b76576a275a265a270a250a2a082a072
private theorem box30498_2_gram36_checked : box30498_2_gram36.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box30498_2_gram36_run (by decide +kernel)

private def box30498_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram35_right.bind (run row30498Orientation.signs 32 0x71b9b7a6ba9696b571a5ba759675b17595a4a954a154b7915471712021a591a4a15454a15497a975a152215095b7b76570a250a2a082a072b762756270a682a5b26576a265a2))).map Grid.toRows)
private def box30498_2_gram37_run0 : Option (Grid 12) := box30498_2_gram37_run0Rows.map Grid.ofRows
private theorem box30498_2_gram37_run0_eq : (box30498_2_gram35_right.bind (run row30498Orientation.signs 32 0x71b9b7a6ba9696b571a5ba759675b17595a4a954a154b7915471712021a591a4a15454a15497a975a152215095b7b76570a250a2a082a072b762756270a682a5b26576a265a2)) = box30498_2_gram37_run0 := by decide +kernel

private def box30498_2_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram37_run0.bind (run row30498Orientation.signs 3 0x71b9b7a6ba96))).map Grid.toRows)
private def box30498_2_gram37_run32 : Option (Grid 12) := box30498_2_gram37_run32Rows.map Grid.ofRows
private theorem box30498_2_gram37_run32_eq : (box30498_2_gram37_run0.bind (run row30498Orientation.signs 3 0x71b9b7a6ba96)) = box30498_2_gram37_run32 := by decide +kernel

private theorem box30498_2_gram37_run : box30498_2_gram35_right.bind (run row30498Orientation.signs 35 0x71b9b7a6ba9696b571a5ba759675b17595a4a954a154b7915471712021a591a4a15454a15497a975a152215095b7b76570a250a2a082a072b762756270a682a5b26576a265a2) = box30498_2_gram37_run32 :=
  run_from_eq row30498Orientation.signs 32 3 0x71b9b7a6ba9696b571a5ba759675b17595a4a954a154b7915471712021a591a4a15454a15497a975a152215095b7b76570a250a2a082a072b762756270a682a5b26576a265a2 box30498_2_gram37_run0_eq (box30498_2_gram37_run32_eq)

def box30498_2_gram37 : Tree 12 := .close 35 0x71b9b7a6ba9696b571a5ba759675b17595a4a954a154b7915471712021a591a4a15454a15497a975a152215095b7b76570a250a2a082a072b762756270a682a5b26576a265a2
private theorem box30498_2_gram37_checked : box30498_2_gram37.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box30498_2_gram37_run (by decide +kernel)

def box30498_2_gram35 : Tree 12 := .split 5 0x70a6b76265a7b7a5b2a5 2 10 (-74860611466207) box30498_2_gram36 box30498_2_gram37
private theorem box30498_2_gram35_checked : box30498_2_gram35.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram34_left = true :=
  Tree.checkToFrom_split_eq box30498_2_gram35_run box30498_2_gram35_left_eq box30498_2_gram35_right_eq box30498_2_gram36_checked box30498_2_gram37_checked

private def box30498_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram34_right.bind (run row30498Orientation.signs 2 0x70a6b7a5))).map Grid.toRows)
private def box30498_2_gram38_run0 : Option (Grid 12) := box30498_2_gram38_run0Rows.map Grid.ofRows
private theorem box30498_2_gram38_run0_eq : (box30498_2_gram34_right.bind (run row30498Orientation.signs 2 0x70a6b7a5)) = box30498_2_gram38_run0 := by decide +kernel

private theorem box30498_2_gram38_run : box30498_2_gram34_right.bind (run row30498Orientation.signs 2 0x70a6b7a5) = box30498_2_gram38_run0 :=
  box30498_2_gram38_run0_eq

private def box30498_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram38_run0 0 0 2 10 (-74860611466207) false).map Grid.toRows)
private def box30498_2_gram38_left : Option (Grid 12) := box30498_2_gram38_leftRows.map Grid.ofRows
private theorem box30498_2_gram38_left_eq : splitChild? row30498Orientation.signs box30498_2_gram38_run0 0 0 2 10 (-74860611466207) false = box30498_2_gram38_left := by decide +kernel

private def box30498_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram38_run0 0 0 2 10 (-74860611466207) true).map Grid.toRows)
private def box30498_2_gram38_right : Option (Grid 12) := box30498_2_gram38_rightRows.map Grid.ofRows
private theorem box30498_2_gram38_right_eq : splitChild? row30498Orientation.signs box30498_2_gram38_run0 0 0 2 10 (-74860611466207) true = box30498_2_gram38_right := by decide +kernel

private def box30498_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram38_left.bind (run row30498Orientation.signs 21 0x405195b754977562b05295b7807387a265a250a2a0726072b76265a7b2a582a576a275a270a2a082a072))).map Grid.toRows)
private def box30498_2_gram39_run0 : Option (Grid 12) := box30498_2_gram39_run0Rows.map Grid.ofRows
private theorem box30498_2_gram39_run0_eq : (box30498_2_gram38_left.bind (run row30498Orientation.signs 21 0x405195b754977562b05295b7807387a265a250a2a0726072b76265a7b2a582a576a275a270a2a082a072)) = box30498_2_gram39_run0 := by decide +kernel

private theorem box30498_2_gram39_run : box30498_2_gram38_left.bind (run row30498Orientation.signs 21 0x405195b754977562b05295b7807387a265a250a2a0726072b76265a7b2a582a576a275a270a2a082a072) = box30498_2_gram39_run0 :=
  box30498_2_gram39_run0_eq

private def box30498_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram39_run0 0 0 5 10 (90839895924027) false).map Grid.toRows)
private def box30498_2_gram39_left : Option (Grid 12) := box30498_2_gram39_leftRows.map Grid.ofRows
private theorem box30498_2_gram39_left_eq : splitChild? row30498Orientation.signs box30498_2_gram39_run0 0 0 5 10 (90839895924027) false = box30498_2_gram39_left := by decide +kernel

private def box30498_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram39_run0 0 0 5 10 (90839895924027) true).map Grid.toRows)
private def box30498_2_gram39_right : Option (Grid 12) := box30498_2_gram39_rightRows.map Grid.ofRows
private theorem box30498_2_gram39_right_eq : splitChild? row30498Orientation.signs box30498_2_gram39_run0 0 0 5 10 (90839895924027) true = box30498_2_gram39_right := by decide +kernel

private def box30498_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram39_left.bind (run row30498Orientation.signs 15 0x50a44051504140bab4975497ba75b7627562b05295b7b765b26575a265a2))).map Grid.toRows)
private def box30498_2_gram40_run0 : Option (Grid 12) := box30498_2_gram40_run0Rows.map Grid.ofRows
private theorem box30498_2_gram40_run0_eq : (box30498_2_gram39_left.bind (run row30498Orientation.signs 15 0x50a44051504140bab4975497ba75b7627562b05295b7b765b26575a265a2)) = box30498_2_gram40_run0 := by decide +kernel

private theorem box30498_2_gram40_run : box30498_2_gram39_left.bind (run row30498Orientation.signs 15 0x50a44051504140bab4975497ba75b7627562b05295b7b765b26575a265a2) = box30498_2_gram40_run0 :=
  box30498_2_gram40_run0_eq

def box30498_2_gram40 : Tree 12 := .close 15 0x50a44051504140bab4975497ba75b7627562b05295b7b765b26575a265a2
private theorem box30498_2_gram40_checked : box30498_2_gram40.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram39_left = true :=
  Tree.checkToFrom_close_eq box30498_2_gram40_run (by decide +kernel)

private def box30498_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram39_right.bind (run row30498Orientation.signs 32 0x80424251405184a054a02150541050a8549742a640a6a0b48073ba62b05240515041648040ba95b7b4975497b7a587a584a5b2a582a5b0a5ba75b765b26575a265a250a2))).map Grid.toRows)
private def box30498_2_gram41_run0 : Option (Grid 12) := box30498_2_gram41_run0Rows.map Grid.ofRows
private theorem box30498_2_gram41_run0_eq : (box30498_2_gram39_right.bind (run row30498Orientation.signs 32 0x80424251405184a054a02150541050a8549742a640a6a0b48073ba62b05240515041648040ba95b7b4975497b7a587a584a5b2a582a5b0a5ba75b765b26575a265a250a2)) = box30498_2_gram41_run0 := by decide +kernel

private def box30498_2_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram41_run0.bind (run row30498Orientation.signs 2 0x80424251))).map Grid.toRows)
private def box30498_2_gram41_run32 : Option (Grid 12) := box30498_2_gram41_run32Rows.map Grid.ofRows
private theorem box30498_2_gram41_run32_eq : (box30498_2_gram41_run0.bind (run row30498Orientation.signs 2 0x80424251)) = box30498_2_gram41_run32 := by decide +kernel

private theorem box30498_2_gram41_run : box30498_2_gram39_right.bind (run row30498Orientation.signs 34 0x80424251405184a054a02150541050a8549742a640a6a0b48073ba62b05240515041648040ba95b7b4975497b7a587a584a5b2a582a5b0a5ba75b765b26575a265a250a2) = box30498_2_gram41_run32 :=
  run_from_eq row30498Orientation.signs 32 2 0x80424251405184a054a02150541050a8549742a640a6a0b48073ba62b05240515041648040ba95b7b4975497b7a587a584a5b2a582a5b0a5ba75b765b26575a265a250a2 box30498_2_gram41_run0_eq (box30498_2_gram41_run32_eq)

def box30498_2_gram41 : Tree 12 := .close 34 0x80424251405184a054a02150541050a8549742a640a6a0b48073ba62b05240515041648040ba95b7b4975497b7a587a584a5b2a582a5b0a5ba75b765b26575a265a250a2
private theorem box30498_2_gram41_checked : box30498_2_gram41.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box30498_2_gram41_run (by decide +kernel)

def box30498_2_gram39 : Tree 12 := .split 21 0x405195b754977562b05295b7807387a265a250a2a0726072b76265a7b2a582a576a275a270a2a082a072 5 10 (90839895924027) box30498_2_gram40 box30498_2_gram41
private theorem box30498_2_gram39_checked : box30498_2_gram39.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box30498_2_gram39_run box30498_2_gram39_left_eq box30498_2_gram39_right_eq box30498_2_gram40_checked box30498_2_gram41_checked

private def box30498_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram38_right.bind (run row30498Orientation.signs 10 0xb762b265807387a2a07265a770a682a576a275a2))).map Grid.toRows)
private def box30498_2_gram42_run0 : Option (Grid 12) := box30498_2_gram42_run0Rows.map Grid.ofRows
private theorem box30498_2_gram42_run0_eq : (box30498_2_gram38_right.bind (run row30498Orientation.signs 10 0xb762b265807387a2a07265a770a682a576a275a2)) = box30498_2_gram42_run0 := by decide +kernel

private theorem box30498_2_gram42_run : box30498_2_gram38_right.bind (run row30498Orientation.signs 10 0xb762b265807387a2a07265a770a682a576a275a2) = box30498_2_gram42_run0 :=
  box30498_2_gram42_run0_eq

private def box30498_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram42_run0 0 0 5 10 (90839895924027) false).map Grid.toRows)
private def box30498_2_gram42_left : Option (Grid 12) := box30498_2_gram42_leftRows.map Grid.ofRows
private theorem box30498_2_gram42_left_eq : splitChild? row30498Orientation.signs box30498_2_gram42_run0 0 0 5 10 (90839895924027) false = box30498_2_gram42_left := by decide +kernel

private def box30498_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram42_run0 0 0 5 10 (90839895924027) true).map Grid.toRows)
private def box30498_2_gram42_right : Option (Grid 12) := box30498_2_gram42_rightRows.map Grid.ofRows
private theorem box30498_2_gram42_right_eq : splitChild? row30498Orientation.signs box30498_2_gram42_run0 0 0 5 10 (90839895924027) true = box30498_2_gram42_right := by decide +kernel

private def box30498_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram42_left.bind (run row30498Orientation.signs 27 0xa5405410549740a550a4a0824051504195b7549740a5807350a2a082b762756295b754b7b49787a582a54075b765b26575a265a250a2))).map Grid.toRows)
private def box30498_2_gram43_run0 : Option (Grid 12) := box30498_2_gram43_run0Rows.map Grid.ofRows
private theorem box30498_2_gram43_run0_eq : (box30498_2_gram42_left.bind (run row30498Orientation.signs 27 0xa5405410549740a550a4a0824051504195b7549740a5807350a2a082b762756295b754b7b49787a582a54075b765b26575a265a250a2)) = box30498_2_gram43_run0 := by decide +kernel

private theorem box30498_2_gram43_run : box30498_2_gram42_left.bind (run row30498Orientation.signs 27 0xa5405410549740a550a4a0824051504195b7549740a5807350a2a082b762756295b754b7b49787a582a54075b765b26575a265a250a2) = box30498_2_gram43_run0 :=
  box30498_2_gram43_run0_eq

def box30498_2_gram43 : Tree 12 := .close 27 0xa5405410549740a550a4a0824051504195b7549740a5807350a2a082b762756295b754b7b49787a582a54075b765b26575a265a250a2
private theorem box30498_2_gram43_checked : box30498_2_gram43.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box30498_2_gram43_run (by decide +kernel)

private def box30498_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram42_right.bind (run row30498Orientation.signs 32 0xa5405410549750b660b540a5b0a450a4a082b05260524051504140ba95b7b4975497ba75807387a250a2a082b762b05295b7b7a582a5b765b26575a265a250a2))).map Grid.toRows)
private def box30498_2_gram44_run0 : Option (Grid 12) := box30498_2_gram44_run0Rows.map Grid.ofRows
private theorem box30498_2_gram44_run0_eq : (box30498_2_gram42_right.bind (run row30498Orientation.signs 32 0xa5405410549750b660b540a5b0a450a4a082b05260524051504140ba95b7b4975497ba75807387a250a2a082b762b05295b7b7a582a5b765b26575a265a250a2)) = box30498_2_gram44_run0 := by decide +kernel

private theorem box30498_2_gram44_run : box30498_2_gram42_right.bind (run row30498Orientation.signs 32 0xa5405410549750b660b540a5b0a450a4a082b05260524051504140ba95b7b4975497ba75807387a250a2a082b762b05295b7b7a582a5b765b26575a265a250a2) = box30498_2_gram44_run0 :=
  box30498_2_gram44_run0_eq

def box30498_2_gram44 : Tree 12 := .close 32 0xa5405410549750b660b540a5b0a450a4a082b05260524051504140ba95b7b4975497ba75807387a250a2a082b762b05295b7b7a582a5b765b26575a265a250a2
private theorem box30498_2_gram44_checked : box30498_2_gram44.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box30498_2_gram44_run (by decide +kernel)

def box30498_2_gram42 : Tree 12 := .split 10 0xb762b265807387a2a07265a770a682a576a275a2 5 10 (90839895924027) box30498_2_gram43 box30498_2_gram44
private theorem box30498_2_gram42_checked : box30498_2_gram42.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram38_right = true :=
  Tree.checkToFrom_split_eq box30498_2_gram42_run box30498_2_gram42_left_eq box30498_2_gram42_right_eq box30498_2_gram43_checked box30498_2_gram44_checked

def box30498_2_gram38 : Tree 12 := .split 2 0x70a6b7a5 2 10 (-74860611466207) box30498_2_gram39 box30498_2_gram42
private theorem box30498_2_gram38_checked : box30498_2_gram38.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram34_right = true :=
  Tree.checkToFrom_split_eq box30498_2_gram38_run box30498_2_gram38_left_eq box30498_2_gram38_right_eq box30498_2_gram39_checked box30498_2_gram42_checked

def box30498_2_gram34 : Tree 12 := .split 3 0xa072876276a2 5 10 (80113272209721) box30498_2_gram35 box30498_2_gram38
private theorem box30498_2_gram34_checked : box30498_2_gram34.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box30498_2_gram34_run box30498_2_gram34_left_eq box30498_2_gram34_right_eq box30498_2_gram35_checked box30498_2_gram38_checked

def box30498_2_gram26 : Tree 12 := .split 0 0x0 2 10 (-86682027774671) box30498_2_gram27 box30498_2_gram34
private theorem box30498_2_gram26_checked : box30498_2_gram26.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box30498_2_gram26_run box30498_2_gram26_left_eq box30498_2_gram26_right_eq box30498_2_gram27_checked box30498_2_gram34_checked

def box30498_2_gram12 : Tree 12 := .split 1 0xa082 5 10 (58660024781109) box30498_2_gram13 box30498_2_gram26
private theorem box30498_2_gram12_checked : box30498_2_gram12.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box30498_2_gram12_run box30498_2_gram12_left_eq box30498_2_gram12_right_eq box30498_2_gram13_checked box30498_2_gram26_checked

private def box30498_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram11_right.bind (run row30498Orientation.signs 18 0x65a7a27676a2a27676a250a2a082a27676a270a6a27676a2a082876242a6a27676a2a062))).map Grid.toRows)
private def box30498_2_gram45_run0 : Option (Grid 12) := box30498_2_gram45_run0Rows.map Grid.ofRows
private theorem box30498_2_gram45_run0_eq : (box30498_2_gram11_right.bind (run row30498Orientation.signs 18 0x65a7a27676a2a27676a250a2a082a27676a270a6a27676a2a082876242a6a27676a2a062)) = box30498_2_gram45_run0 := by decide +kernel

private theorem box30498_2_gram45_run : box30498_2_gram11_right.bind (run row30498Orientation.signs 18 0x65a7a27676a2a27676a250a2a082a27676a270a6a27676a2a082876242a6a27676a2a062) = box30498_2_gram45_run0 :=
  box30498_2_gram45_run0_eq

private def box30498_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram45_run0 0 0 5 10 (58660024781109) false).map Grid.toRows)
private def box30498_2_gram45_left : Option (Grid 12) := box30498_2_gram45_leftRows.map Grid.ofRows
private theorem box30498_2_gram45_left_eq : splitChild? row30498Orientation.signs box30498_2_gram45_run0 0 0 5 10 (58660024781109) false = box30498_2_gram45_left := by decide +kernel

private def box30498_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram45_run0 0 0 5 10 (58660024781109) true).map Grid.toRows)
private def box30498_2_gram45_right : Option (Grid 12) := box30498_2_gram45_rightRows.map Grid.ofRows
private theorem box30498_2_gram45_right_eq : splitChild? row30498Orientation.signs box30498_2_gram45_run0 0 0 5 10 (58660024781109) true = box30498_2_gram45_right := by decide +kernel

private def box30498_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram45_left.bind (run row30498Orientation.signs 29 0xa15454a2a1524251a5414210549774a540a5a154a1525471712095b7b7a6b76565a270a2ba62b76275622150a276b26576a265a250a2a08265a0))).map Grid.toRows)
private def box30498_2_gram46_run0 : Option (Grid 12) := box30498_2_gram46_run0Rows.map Grid.ofRows
private theorem box30498_2_gram46_run0_eq : (box30498_2_gram45_left.bind (run row30498Orientation.signs 29 0xa15454a2a1524251a5414210549774a540a5a154a1525471712095b7b7a6b76565a270a2ba62b76275622150a276b26576a265a250a2a08265a0)) = box30498_2_gram46_run0 := by decide +kernel

private theorem box30498_2_gram46_run : box30498_2_gram45_left.bind (run row30498Orientation.signs 29 0xa15454a2a1524251a5414210549774a540a5a154a1525471712095b7b7a6b76565a270a2ba62b76275622150a276b26576a265a250a2a08265a0) = box30498_2_gram46_run0 :=
  box30498_2_gram46_run0_eq

def box30498_2_gram46 : Tree 12 := .close 29 0xa15454a2a1524251a5414210549774a540a5a154a1525471712095b7b7a6b76565a270a2ba62b76275622150a276b26576a265a250a2a08265a0
private theorem box30498_2_gram46_checked : box30498_2_gram46.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram45_left = true :=
  Tree.checkToFrom_close_eq box30498_2_gram46_run (by decide +kernel)

private def box30498_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram45_right.bind (run row30498Orientation.signs 32 0x7120a276807387a276a26072b4712150a1207120b7a6a276b76576a265a270a250a2a082ba627562a27676a265a2b762b0522150a276b26576a265a250a2a082))).map Grid.toRows)
private def box30498_2_gram47_run0 : Option (Grid 12) := box30498_2_gram47_run0Rows.map Grid.ofRows
private theorem box30498_2_gram47_run0_eq : (box30498_2_gram45_right.bind (run row30498Orientation.signs 32 0x7120a276807387a276a26072b4712150a1207120b7a6a276b76576a265a270a250a2a082ba627562a27676a265a2b762b0522150a276b26576a265a250a2a082)) = box30498_2_gram47_run0 := by decide +kernel

private theorem box30498_2_gram47_run : box30498_2_gram45_right.bind (run row30498Orientation.signs 32 0x7120a276807387a276a26072b4712150a1207120b7a6a276b76576a265a270a250a2a082ba627562a27676a265a2b762b0522150a276b26576a265a250a2a082) = box30498_2_gram47_run0 :=
  box30498_2_gram47_run0_eq

private def box30498_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram47_run0 0 0 5 10 (80113272209721) false).map Grid.toRows)
private def box30498_2_gram47_left : Option (Grid 12) := box30498_2_gram47_leftRows.map Grid.ofRows
private theorem box30498_2_gram47_left_eq : splitChild? row30498Orientation.signs box30498_2_gram47_run0 0 0 5 10 (80113272209721) false = box30498_2_gram47_left := by decide +kernel

private def box30498_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_2_gram47_run0 0 0 5 10 (80113272209721) true).map Grid.toRows)
private def box30498_2_gram47_right : Option (Grid 12) := box30498_2_gram47_rightRows.map Grid.ofRows
private theorem box30498_2_gram47_right_eq : splitChild? row30498Orientation.signs box30498_2_gram47_run0 0 0 5 10 (80113272209721) true = box30498_2_gram47_right := by decide +kernel

private def box30498_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram47_left.bind (run row30498Orientation.signs 16 0xa15454a2a15254a14251a541215042ba54b7b497ba75b765b26565a250a2a152))).map Grid.toRows)
private def box30498_2_gram48_run0 : Option (Grid 12) := box30498_2_gram48_run0Rows.map Grid.ofRows
private theorem box30498_2_gram48_run0_eq : (box30498_2_gram47_left.bind (run row30498Orientation.signs 16 0xa15454a2a15254a14251a541215042ba54b7b497ba75b765b26565a250a2a152)) = box30498_2_gram48_run0 := by decide +kernel

private theorem box30498_2_gram48_run : box30498_2_gram47_left.bind (run row30498Orientation.signs 16 0xa15454a2a15254a14251a541215042ba54b7b497ba75b765b26565a250a2a152) = box30498_2_gram48_run0 :=
  box30498_2_gram48_run0_eq

def box30498_2_gram48 : Tree 12 := .close 16 0xa15454a2a15254a14251a541215042ba54b7b497ba75b765b26565a250a2a152
private theorem box30498_2_gram48_checked : box30498_2_gram48.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram47_left = true :=
  Tree.checkToFrom_close_eq box30498_2_gram48_run (by decide +kernel)

private def box30498_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_2_gram47_right.bind (run row30498Orientation.signs 19 0x60b5b0a450a4a082ba62b4714051504140ba54b7b49782a5ba75b765b265b06575a265a250a2))).map Grid.toRows)
private def box30498_2_gram49_run0 : Option (Grid 12) := box30498_2_gram49_run0Rows.map Grid.ofRows
private theorem box30498_2_gram49_run0_eq : (box30498_2_gram47_right.bind (run row30498Orientation.signs 19 0x60b5b0a450a4a082ba62b4714051504140ba54b7b49782a5ba75b765b265b06575a265a250a2)) = box30498_2_gram49_run0 := by decide +kernel

private theorem box30498_2_gram49_run : box30498_2_gram47_right.bind (run row30498Orientation.signs 19 0x60b5b0a450a4a082ba62b4714051504140ba54b7b49782a5ba75b765b265b06575a265a250a2) = box30498_2_gram49_run0 :=
  box30498_2_gram49_run0_eq

def box30498_2_gram49 : Tree 12 := .close 19 0x60b5b0a450a4a082ba62b4714051504140ba54b7b49782a5ba75b765b265b06575a265a250a2
private theorem box30498_2_gram49_checked : box30498_2_gram49.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram47_right = true :=
  Tree.checkToFrom_close_eq box30498_2_gram49_run (by decide +kernel)

def box30498_2_gram47 : Tree 12 := .split 32 0x7120a276807387a276a26072b4712150a1207120b7a6a276b76576a265a270a250a2a082ba627562a27676a265a2b762b0522150a276b26576a265a250a2a082 5 10 (80113272209721) box30498_2_gram48 box30498_2_gram49
private theorem box30498_2_gram47_checked : box30498_2_gram47.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram45_right = true :=
  Tree.checkToFrom_split_eq box30498_2_gram47_run box30498_2_gram47_left_eq box30498_2_gram47_right_eq box30498_2_gram48_checked box30498_2_gram49_checked

def box30498_2_gram45 : Tree 12 := .split 18 0x65a7a27676a2a27676a250a2a082a27676a270a6a27676a2a082876242a6a27676a2a062 5 10 (58660024781109) box30498_2_gram46 box30498_2_gram47
private theorem box30498_2_gram45_checked : box30498_2_gram45.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box30498_2_gram45_run box30498_2_gram45_left_eq box30498_2_gram45_right_eq box30498_2_gram46_checked box30498_2_gram47_checked

def box30498_2_gram11 : Tree 12 := .split 0 0x0 2 10 (-63039195157743) box30498_2_gram12 box30498_2_gram45
theorem box30498_2_gram11_checked : box30498_2_gram11.checkToFrom row30498Orientation.signs (fun _ => false) box30498_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box30498_2_gram11_run box30498_2_gram11_left_eq box30498_2_gram11_right_eq box30498_2_gram12_checked box30498_2_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
