module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box01.Bounds

/-! # Gram checks for row 30498 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30498_1_gram11_run : box30498_1_gram10_left.bind (run row30498Orientation.signs 0 0x0) = box30498_1_gram10_left :=
  run_from_zero row30498Orientation.signs 0 box30498_1_gram10_left

private def box30498_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram10_left 0 0 2 10 (-62142239410325) false).map Grid.toRows)
private def box30498_1_gram11_left : Option (Grid 12) := box30498_1_gram11_leftRows.map Grid.ofRows
private theorem box30498_1_gram11_left_eq : splitChild? row30498Orientation.signs box30498_1_gram10_left 0 0 2 10 (-62142239410325) false = box30498_1_gram11_left := by decide +kernel

private def box30498_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram10_left 0 0 2 10 (-62142239410325) true).map Grid.toRows)
private def box30498_1_gram11_right : Option (Grid 12) := box30498_1_gram11_rightRows.map Grid.ofRows
private theorem box30498_1_gram11_right_eq : splitChild? row30498Orientation.signs box30498_1_gram10_left 0 0 2 10 (-62142239410325) true = box30498_1_gram11_right := by decide +kernel

private def box30498_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram11_left.bind (run row30498Orientation.signs 1 0xa082))).map Grid.toRows)
private def box30498_1_gram12_run0 : Option (Grid 12) := box30498_1_gram12_run0Rows.map Grid.ofRows
private theorem box30498_1_gram12_run0_eq : (box30498_1_gram11_left.bind (run row30498Orientation.signs 1 0xa082)) = box30498_1_gram12_run0 := by decide +kernel

private theorem box30498_1_gram12_run : box30498_1_gram11_left.bind (run row30498Orientation.signs 1 0xa082) = box30498_1_gram12_run0 :=
  box30498_1_gram12_run0_eq

private def box30498_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram12_run0 0 0 5 10 (58243955641273) false).map Grid.toRows)
private def box30498_1_gram12_left : Option (Grid 12) := box30498_1_gram12_leftRows.map Grid.ofRows
private theorem box30498_1_gram12_left_eq : splitChild? row30498Orientation.signs box30498_1_gram12_run0 0 0 5 10 (58243955641273) false = box30498_1_gram12_left := by decide +kernel

private def box30498_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram12_run0 0 0 5 10 (58243955641273) true).map Grid.toRows)
private def box30498_1_gram12_right : Option (Grid 12) := box30498_1_gram12_rightRows.map Grid.ofRows
private theorem box30498_1_gram12_right_eq : splitChild? row30498Orientation.signs box30498_1_gram12_run0 0 0 5 10 (58243955641273) true = box30498_1_gram12_right := by decide +kernel

private theorem box30498_1_gram13_run : box30498_1_gram12_left.bind (run row30498Orientation.signs 0 0x0) = box30498_1_gram12_left :=
  run_from_zero row30498Orientation.signs 0 box30498_1_gram12_left

private def box30498_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram12_left 0 0 2 10 (-85872992000668) false).map Grid.toRows)
private def box30498_1_gram13_left : Option (Grid 12) := box30498_1_gram13_leftRows.map Grid.ofRows
private theorem box30498_1_gram13_left_eq : splitChild? row30498Orientation.signs box30498_1_gram12_left 0 0 2 10 (-85872992000668) false = box30498_1_gram13_left := by decide +kernel

private def box30498_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram12_left 0 0 2 10 (-85872992000668) true).map Grid.toRows)
private def box30498_1_gram13_right : Option (Grid 12) := box30498_1_gram13_rightRows.map Grid.ofRows
private theorem box30498_1_gram13_right_eq : splitChild? row30498Orientation.signs box30498_1_gram12_left 0 0 2 10 (-85872992000668) true = box30498_1_gram13_right := by decide +kernel

private def box30498_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram13_left.bind (run row30498Orientation.signs 9 0x756265a270a2a07265a770a676a2a082a072))).map Grid.toRows)
private def box30498_1_gram14_run0 : Option (Grid 12) := box30498_1_gram14_run0Rows.map Grid.ofRows
private theorem box30498_1_gram14_run0_eq : (box30498_1_gram13_left.bind (run row30498Orientation.signs 9 0x756265a270a2a07265a770a676a2a082a072)) = box30498_1_gram14_run0 := by decide +kernel

private theorem box30498_1_gram14_run : box30498_1_gram13_left.bind (run row30498Orientation.signs 9 0x756265a270a2a07265a770a676a2a082a072) = box30498_1_gram14_run0 :=
  box30498_1_gram14_run0_eq

private def box30498_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram14_run0 0 0 5 10 (36462344935456) false).map Grid.toRows)
private def box30498_1_gram14_left : Option (Grid 12) := box30498_1_gram14_leftRows.map Grid.ofRows
private theorem box30498_1_gram14_left_eq : splitChild? row30498Orientation.signs box30498_1_gram14_run0 0 0 5 10 (36462344935456) false = box30498_1_gram14_left := by decide +kernel

private def box30498_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram14_run0 0 0 5 10 (36462344935456) true).map Grid.toRows)
private def box30498_1_gram14_right : Option (Grid 12) := box30498_1_gram14_rightRows.map Grid.ofRows
private theorem box30498_1_gram14_right_eq : splitChild? row30498Orientation.signs box30498_1_gram14_run0 0 0 5 10 (36462344935456) true = box30498_1_gram14_right := by decide +kernel

private def box30498_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram14_left.bind (run row30498Orientation.signs 31 0x97659574756296b165b995b69574917496b19671547196b574a571a595749174a1546152547174a571a521a5a15454717120a152215054a850a865a250a2))).map Grid.toRows)
private def box30498_1_gram15_run0 : Option (Grid 12) := box30498_1_gram15_run0Rows.map Grid.ofRows
private theorem box30498_1_gram15_run0_eq : (box30498_1_gram14_left.bind (run row30498Orientation.signs 31 0x97659574756296b165b995b69574917496b19671547196b574a571a595749174a1546152547174a571a521a5a15454717120a152215054a850a865a250a2)) = box30498_1_gram15_run0 := by decide +kernel

private theorem box30498_1_gram15_run : box30498_1_gram14_left.bind (run row30498Orientation.signs 31 0x97659574756296b165b995b69574917496b19671547196b574a571a595749174a1546152547174a571a521a5a15454717120a152215054a850a865a250a2) = box30498_1_gram15_run0 :=
  box30498_1_gram15_run0_eq

def box30498_1_gram15 : Tree 12 := .close 31 0x97659574756296b165b995b69574917496b19671547196b574a571a595749174a1546152547174a571a521a5a15454717120a152215054a850a865a250a2
private theorem box30498_1_gram15_checked : box30498_1_gram15.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box30498_1_gram15_run (by decide +kernel)

private def box30498_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram14_right.bind (run row30498Orientation.signs 5 0xb7627562b7a5b2a565a2))).map Grid.toRows)
private def box30498_1_gram16_run0 : Option (Grid 12) := box30498_1_gram16_run0Rows.map Grid.ofRows
private theorem box30498_1_gram16_run0_eq : (box30498_1_gram14_right.bind (run row30498Orientation.signs 5 0xb7627562b7a5b2a565a2)) = box30498_1_gram16_run0 := by decide +kernel

private theorem box30498_1_gram16_run : box30498_1_gram14_right.bind (run row30498Orientation.signs 5 0xb7627562b7a5b2a565a2) = box30498_1_gram16_run0 :=
  box30498_1_gram16_run0_eq

private def box30498_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram16_run0 0 0 2 10 (-97738368295839) false).map Grid.toRows)
private def box30498_1_gram16_left : Option (Grid 12) := box30498_1_gram16_leftRows.map Grid.ofRows
private theorem box30498_1_gram16_left_eq : splitChild? row30498Orientation.signs box30498_1_gram16_run0 0 0 2 10 (-97738368295839) false = box30498_1_gram16_left := by decide +kernel

private def box30498_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram16_run0 0 0 2 10 (-97738368295839) true).map Grid.toRows)
private def box30498_1_gram16_right : Option (Grid 12) := box30498_1_gram16_rightRows.map Grid.ofRows
private theorem box30498_1_gram16_right_eq : splitChild? row30498Orientation.signs box30498_1_gram16_run0 0 0 2 10 (-97738368295839) true = box30498_1_gram16_right := by decide +kernel

private def box30498_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram16_left.bind (run row30498Orientation.signs 14 0xa0545471405171205497215095b7b76576a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_1_gram17_run0 : Option (Grid 12) := box30498_1_gram17_run0Rows.map Grid.ofRows
private theorem box30498_1_gram17_run0_eq : (box30498_1_gram16_left.bind (run row30498Orientation.signs 14 0xa0545471405171205497215095b7b76576a265a270a250a2a082a072)) = box30498_1_gram17_run0 := by decide +kernel

private theorem box30498_1_gram17_run : box30498_1_gram16_left.bind (run row30498Orientation.signs 14 0xa0545471405171205497215095b7b76576a265a270a250a2a082a072) = box30498_1_gram17_run0 :=
  box30498_1_gram17_run0_eq

def box30498_1_gram17 : Tree 12 := .close 14 0xa0545471405171205497215095b7b76576a265a270a250a2a082a072
private theorem box30498_1_gram17_checked : box30498_1_gram17.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box30498_1_gram17_run (by decide +kernel)

private def box30498_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram16_right.bind (run row30498Orientation.signs 16 0xa9545471a541712095b75497a9757562a152215095b7b76576a265a270a250a2))).map Grid.toRows)
private def box30498_1_gram18_run0 : Option (Grid 12) := box30498_1_gram18_run0Rows.map Grid.ofRows
private theorem box30498_1_gram18_run0_eq : (box30498_1_gram16_right.bind (run row30498Orientation.signs 16 0xa9545471a541712095b75497a9757562a152215095b7b76576a265a270a250a2)) = box30498_1_gram18_run0 := by decide +kernel

private theorem box30498_1_gram18_run : box30498_1_gram16_right.bind (run row30498Orientation.signs 16 0xa9545471a541712095b75497a9757562a152215095b7b76576a265a270a250a2) = box30498_1_gram18_run0 :=
  box30498_1_gram18_run0_eq

def box30498_1_gram18 : Tree 12 := .close 16 0xa9545471a541712095b75497a9757562a152215095b7b76576a265a270a250a2
private theorem box30498_1_gram18_checked : box30498_1_gram18.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box30498_1_gram18_run (by decide +kernel)

def box30498_1_gram16 : Tree 12 := .split 5 0xb7627562b7a5b2a565a2 2 10 (-97738368295839) box30498_1_gram17 box30498_1_gram18
private theorem box30498_1_gram16_checked : box30498_1_gram16.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box30498_1_gram16_run box30498_1_gram16_left_eq box30498_1_gram16_right_eq box30498_1_gram17_checked box30498_1_gram18_checked

def box30498_1_gram14 : Tree 12 := .split 9 0x756265a270a2a07265a770a676a2a082a072 5 10 (36462344935456) box30498_1_gram15 box30498_1_gram16
private theorem box30498_1_gram14_checked : box30498_1_gram14.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box30498_1_gram14_run box30498_1_gram14_left_eq box30498_1_gram14_right_eq box30498_1_gram15_checked box30498_1_gram16_checked

private def box30498_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram13_right.bind (run row30498Orientation.signs 5 0x215065a776a250a2a062))).map Grid.toRows)
private def box30498_1_gram19_run0 : Option (Grid 12) := box30498_1_gram19_run0Rows.map Grid.ofRows
private theorem box30498_1_gram19_run0_eq : (box30498_1_gram13_right.bind (run row30498Orientation.signs 5 0x215065a776a250a2a062)) = box30498_1_gram19_run0 := by decide +kernel

private theorem box30498_1_gram19_run : box30498_1_gram13_right.bind (run row30498Orientation.signs 5 0x215065a776a250a2a062) = box30498_1_gram19_run0 :=
  box30498_1_gram19_run0_eq

private def box30498_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram19_run0 0 0 5 10 (36462344935456) false).map Grid.toRows)
private def box30498_1_gram19_left : Option (Grid 12) := box30498_1_gram19_leftRows.map Grid.ofRows
private theorem box30498_1_gram19_left_eq : splitChild? row30498Orientation.signs box30498_1_gram19_run0 0 0 5 10 (36462344935456) false = box30498_1_gram19_left := by decide +kernel

private def box30498_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram19_run0 0 0 5 10 (36462344935456) true).map Grid.toRows)
private def box30498_1_gram19_right : Option (Grid 12) := box30498_1_gram19_rightRows.map Grid.ofRows
private theorem box30498_1_gram19_right_eq : splitChild? row30498Orientation.signs box30498_1_gram19_run0 0 0 5 10 (36462344935456) true = box30498_1_gram19_right := by decide +kernel

private def box30498_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram19_left.bind (run row30498Orientation.signs 32 0x91746152b761421074a542a571a521a540a5a15461525471421074a571a540a55471712021a5a15470a250a2a082a072b76254a1b2a582a570a5b265a15465a250a2a152))).map Grid.toRows)
private def box30498_1_gram20_run0 : Option (Grid 12) := box30498_1_gram20_run0Rows.map Grid.ofRows
private theorem box30498_1_gram20_run0_eq : (box30498_1_gram19_left.bind (run row30498Orientation.signs 32 0x91746152b761421074a542a571a521a540a5a15461525471421074a571a540a55471712021a5a15470a250a2a082a072b76254a1b2a582a570a5b265a15465a250a2a152)) = box30498_1_gram20_run0 := by decide +kernel

private def box30498_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram20_run0.bind (run row30498Orientation.signs 2 0x91746152))).map Grid.toRows)
private def box30498_1_gram20_run32 : Option (Grid 12) := box30498_1_gram20_run32Rows.map Grid.ofRows
private theorem box30498_1_gram20_run32_eq : (box30498_1_gram20_run0.bind (run row30498Orientation.signs 2 0x91746152)) = box30498_1_gram20_run32 := by decide +kernel

private theorem box30498_1_gram20_run : box30498_1_gram19_left.bind (run row30498Orientation.signs 34 0x91746152b761421074a542a571a521a540a5a15461525471421074a571a540a55471712021a5a15470a250a2a082a072b76254a1b2a582a570a5b265a15465a250a2a152) = box30498_1_gram20_run32 :=
  run_from_eq row30498Orientation.signs 32 2 0x91746152b761421074a542a571a521a540a5a15461525471421074a571a540a55471712021a5a15470a250a2a082a072b76254a1b2a582a570a5b265a15465a250a2a152 box30498_1_gram20_run0_eq (box30498_1_gram20_run32_eq)

private def box30498_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram20_run32 0 0 2 10 (-74007615705497) false).map Grid.toRows)
private def box30498_1_gram20_left : Option (Grid 12) := box30498_1_gram20_leftRows.map Grid.ofRows
private theorem box30498_1_gram20_left_eq : splitChild? row30498Orientation.signs box30498_1_gram20_run32 0 0 2 10 (-74007615705497) false = box30498_1_gram20_left := by decide +kernel

private def box30498_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram20_run32 0 0 2 10 (-74007615705497) true).map Grid.toRows)
private def box30498_1_gram20_right : Option (Grid 12) := box30498_1_gram20_rightRows.map Grid.ofRows
private theorem box30498_1_gram20_right_eq : splitChild? row30498Orientation.signs box30498_1_gram20_run32 0 0 2 10 (-74007615705497) true = box30498_1_gram20_right := by decide +kernel

private def box30498_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram20_left.bind (run row30498Orientation.signs 21 0xb197b7a697b5ba75b175b794957491747562ba52b4715471b761712074a5b26576a275a265a270a2a082))).map Grid.toRows)
private def box30498_1_gram21_run0 : Option (Grid 12) := box30498_1_gram21_run0Rows.map Grid.ofRows
private theorem box30498_1_gram21_run0_eq : (box30498_1_gram20_left.bind (run row30498Orientation.signs 21 0xb197b7a697b5ba75b175b794957491747562ba52b4715471b761712074a5b26576a275a265a270a2a082)) = box30498_1_gram21_run0 := by decide +kernel

private theorem box30498_1_gram21_run : box30498_1_gram20_left.bind (run row30498Orientation.signs 21 0xb197b7a697b5ba75b175b794957491747562ba52b4715471b761712074a5b26576a275a265a270a2a082) = box30498_1_gram21_run0 :=
  box30498_1_gram21_run0_eq

def box30498_1_gram21 : Tree 12 := .close 21 0xb197b7a697b5ba75b175b794957491747562ba52b4715471b761712074a5b26576a275a265a270a2a082
private theorem box30498_1_gram21_checked : box30498_1_gram21.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box30498_1_gram21_run (by decide +kernel)

private def box30498_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram20_right.bind (run row30498Orientation.signs 21 0x927696b592659574927454a2421095b795b6b7a696b574a592a540a5957476a275a265a254a250a29671))).map Grid.toRows)
private def box30498_1_gram22_run0 : Option (Grid 12) := box30498_1_gram22_run0Rows.map Grid.ofRows
private theorem box30498_1_gram22_run0_eq : (box30498_1_gram20_right.bind (run row30498Orientation.signs 21 0x927696b592659574927454a2421095b795b6b7a696b574a592a540a5957476a275a265a254a250a29671)) = box30498_1_gram22_run0 := by decide +kernel

private theorem box30498_1_gram22_run : box30498_1_gram20_right.bind (run row30498Orientation.signs 21 0x927696b592659574927454a2421095b795b6b7a696b574a592a540a5957476a275a265a254a250a29671) = box30498_1_gram22_run0 :=
  box30498_1_gram22_run0_eq

def box30498_1_gram22 : Tree 12 := .close 21 0x927696b592659574927454a2421095b795b6b7a696b574a592a540a5957476a275a265a254a250a29671
private theorem box30498_1_gram22_checked : box30498_1_gram22.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box30498_1_gram22_run (by decide +kernel)

def box30498_1_gram20 : Tree 12 := .split 34 0x91746152b761421074a542a571a521a540a5a15461525471421074a571a540a55471712021a5a15470a250a2a082a072b76254a1b2a582a570a5b265a15465a250a2a152 2 10 (-74007615705497) box30498_1_gram21 box30498_1_gram22
private theorem box30498_1_gram20_checked : box30498_1_gram20.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box30498_1_gram20_run box30498_1_gram20_left_eq box30498_1_gram20_right_eq box30498_1_gram21_checked box30498_1_gram22_checked

private def box30498_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram19_right.bind (run row30498Orientation.signs 6 0x70a5a072756270a565a2a152))).map Grid.toRows)
private def box30498_1_gram23_run0 : Option (Grid 12) := box30498_1_gram23_run0Rows.map Grid.ofRows
private theorem box30498_1_gram23_run0_eq : (box30498_1_gram19_right.bind (run row30498Orientation.signs 6 0x70a5a072756270a565a2a152)) = box30498_1_gram23_run0 := by decide +kernel

private theorem box30498_1_gram23_run : box30498_1_gram19_right.bind (run row30498Orientation.signs 6 0x70a5a072756270a565a2a152) = box30498_1_gram23_run0 :=
  box30498_1_gram23_run0_eq

private def box30498_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram23_run0 0 0 2 10 (-74007615705497) false).map Grid.toRows)
private def box30498_1_gram23_left : Option (Grid 12) := box30498_1_gram23_leftRows.map Grid.ofRows
private theorem box30498_1_gram23_left_eq : splitChild? row30498Orientation.signs box30498_1_gram23_run0 0 0 2 10 (-74007615705497) false = box30498_1_gram23_left := by decide +kernel

private def box30498_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram23_run0 0 0 2 10 (-74007615705497) true).map Grid.toRows)
private def box30498_1_gram23_right : Option (Grid 12) := box30498_1_gram23_rightRows.map Grid.ofRows
private theorem box30498_1_gram23_right_eq : splitChild? row30498Orientation.signs box30498_1_gram23_run0 0 0 2 10 (-74007615705497) true = box30498_1_gram23_right := by decide +kernel

private def box30498_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram23_left.bind (run row30498Orientation.signs 22 0xb794b754b47154717120b49774a5b765b7627562547121507120b2a5b26576a275a265a270a250a2a08254a1))).map Grid.toRows)
private def box30498_1_gram24_run0 : Option (Grid 12) := box30498_1_gram24_run0Rows.map Grid.ofRows
private theorem box30498_1_gram24_run0_eq : (box30498_1_gram23_left.bind (run row30498Orientation.signs 22 0xb794b754b47154717120b49774a5b765b7627562547121507120b2a5b26576a275a265a270a250a2a08254a1)) = box30498_1_gram24_run0 := by decide +kernel

private theorem box30498_1_gram24_run : box30498_1_gram23_left.bind (run row30498Orientation.signs 22 0xb794b754b47154717120b49774a5b765b7627562547121507120b2a5b26576a275a265a270a250a2a08254a1) = box30498_1_gram24_run0 :=
  box30498_1_gram24_run0_eq

def box30498_1_gram24 : Tree 12 := .close 22 0xb794b754b47154717120b49774a5b765b7627562547121507120b2a5b26576a275a265a270a250a2a08254a1
private theorem box30498_1_gram24_checked : box30498_1_gram24.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box30498_1_gram24_run (by decide +kernel)

private def box30498_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram23_right.bind (run row30498Orientation.signs 32 0x754171b95497957697b596b574a5b7959675b79495749174b4715471b761712095b774a521a5b765a154b7627562a152615254717120b7a6b26576a275a265a270a2a07254a1))).map Grid.toRows)
private def box30498_1_gram25_run0 : Option (Grid 12) := box30498_1_gram25_run0Rows.map Grid.ofRows
private theorem box30498_1_gram25_run0_eq : (box30498_1_gram23_right.bind (run row30498Orientation.signs 32 0x754171b95497957697b596b574a5b7959675b79495749174b4715471b761712095b774a521a5b765a154b7627562a152615254717120b7a6b26576a275a265a270a2a07254a1)) = box30498_1_gram25_run0 := by decide +kernel

private def box30498_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram25_run0.bind (run row30498Orientation.signs 3 0x754171b95497))).map Grid.toRows)
private def box30498_1_gram25_run32 : Option (Grid 12) := box30498_1_gram25_run32Rows.map Grid.ofRows
private theorem box30498_1_gram25_run32_eq : (box30498_1_gram25_run0.bind (run row30498Orientation.signs 3 0x754171b95497)) = box30498_1_gram25_run32 := by decide +kernel

private theorem box30498_1_gram25_run : box30498_1_gram23_right.bind (run row30498Orientation.signs 35 0x754171b95497957697b596b574a5b7959675b79495749174b4715471b761712095b774a521a5b765a154b7627562a152615254717120b7a6b26576a275a265a270a2a07254a1) = box30498_1_gram25_run32 :=
  run_from_eq row30498Orientation.signs 32 3 0x754171b95497957697b596b574a5b7959675b79495749174b4715471b761712095b774a521a5b765a154b7627562a152615254717120b7a6b26576a275a265a270a2a07254a1 box30498_1_gram25_run0_eq (box30498_1_gram25_run32_eq)

def box30498_1_gram25 : Tree 12 := .close 35 0x754171b95497957697b596b574a5b7959675b79495749174b4715471b761712095b774a521a5b765a154b7627562a152615254717120b7a6b26576a275a265a270a2a07254a1
private theorem box30498_1_gram25_checked : box30498_1_gram25.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box30498_1_gram25_run (by decide +kernel)

def box30498_1_gram23 : Tree 12 := .split 6 0x70a5a072756270a565a2a152 2 10 (-74007615705497) box30498_1_gram24 box30498_1_gram25
private theorem box30498_1_gram23_checked : box30498_1_gram23.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box30498_1_gram23_run box30498_1_gram23_left_eq box30498_1_gram23_right_eq box30498_1_gram24_checked box30498_1_gram25_checked

def box30498_1_gram19 : Tree 12 := .split 5 0x215065a776a250a2a062 5 10 (36462344935456) box30498_1_gram20 box30498_1_gram23
private theorem box30498_1_gram19_checked : box30498_1_gram19.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box30498_1_gram19_run box30498_1_gram19_left_eq box30498_1_gram19_right_eq box30498_1_gram20_checked box30498_1_gram23_checked

def box30498_1_gram13 : Tree 12 := .split 0 0x0 2 10 (-85872992000668) box30498_1_gram14 box30498_1_gram19
private theorem box30498_1_gram13_checked : box30498_1_gram13.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box30498_1_gram13_run box30498_1_gram13_left_eq box30498_1_gram13_right_eq box30498_1_gram14_checked box30498_1_gram19_checked

private theorem box30498_1_gram26_run : box30498_1_gram12_right.bind (run row30498Orientation.signs 0 0x0) = box30498_1_gram12_right :=
  run_from_zero row30498Orientation.signs 0 box30498_1_gram12_right

private def box30498_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram12_right 0 0 2 10 (-85872992000668) false).map Grid.toRows)
private def box30498_1_gram26_left : Option (Grid 12) := box30498_1_gram26_leftRows.map Grid.ofRows
private theorem box30498_1_gram26_left_eq : splitChild? row30498Orientation.signs box30498_1_gram12_right 0 0 2 10 (-85872992000668) false = box30498_1_gram26_left := by decide +kernel

private def box30498_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram12_right 0 0 2 10 (-85872992000668) true).map Grid.toRows)
private def box30498_1_gram26_right : Option (Grid 12) := box30498_1_gram26_rightRows.map Grid.ofRows
private theorem box30498_1_gram26_right_eq : splitChild? row30498Orientation.signs box30498_1_gram12_right 0 0 2 10 (-85872992000668) true = box30498_1_gram26_right := by decide +kernel

private def box30498_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram26_left.bind (run row30498Orientation.signs 6 0xa072607270a676a2a082a072))).map Grid.toRows)
private def box30498_1_gram27_run0 : Option (Grid 12) := box30498_1_gram27_run0Rows.map Grid.ofRows
private theorem box30498_1_gram27_run0_eq : (box30498_1_gram26_left.bind (run row30498Orientation.signs 6 0xa072607270a676a2a082a072)) = box30498_1_gram27_run0 := by decide +kernel

private theorem box30498_1_gram27_run : box30498_1_gram26_left.bind (run row30498Orientation.signs 6 0xa072607270a676a2a082a072) = box30498_1_gram27_run0 :=
  box30498_1_gram27_run0_eq

private def box30498_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram27_run0 0 0 5 10 (80025566347090) false).map Grid.toRows)
private def box30498_1_gram27_left : Option (Grid 12) := box30498_1_gram27_leftRows.map Grid.ofRows
private theorem box30498_1_gram27_left_eq : splitChild? row30498Orientation.signs box30498_1_gram27_run0 0 0 5 10 (80025566347090) false = box30498_1_gram27_left := by decide +kernel

private def box30498_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram27_run0 0 0 5 10 (80025566347090) true).map Grid.toRows)
private def box30498_1_gram27_right : Option (Grid 12) := box30498_1_gram27_rightRows.map Grid.ofRows
private theorem box30498_1_gram27_right_eq : splitChild? row30498Orientation.signs box30498_1_gram27_run0 0 0 5 10 (80025566347090) true = box30498_1_gram27_right := by decide +kernel

private def box30498_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram27_left.bind (run row30498Orientation.signs 5 0x65a0b76250a8b7a5b2a5))).map Grid.toRows)
private def box30498_1_gram28_run0 : Option (Grid 12) := box30498_1_gram28_run0Rows.map Grid.ofRows
private theorem box30498_1_gram28_run0_eq : (box30498_1_gram27_left.bind (run row30498Orientation.signs 5 0x65a0b76250a8b7a5b2a5)) = box30498_1_gram28_run0 := by decide +kernel

private theorem box30498_1_gram28_run : box30498_1_gram27_left.bind (run row30498Orientation.signs 5 0x65a0b76250a8b7a5b2a5) = box30498_1_gram28_run0 :=
  box30498_1_gram28_run0_eq

private def box30498_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram28_run0 0 0 2 10 (-97738368295839) false).map Grid.toRows)
private def box30498_1_gram28_left : Option (Grid 12) := box30498_1_gram28_leftRows.map Grid.ofRows
private theorem box30498_1_gram28_left_eq : splitChild? row30498Orientation.signs box30498_1_gram28_run0 0 0 2 10 (-97738368295839) false = box30498_1_gram28_left := by decide +kernel

private def box30498_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram28_run0 0 0 2 10 (-97738368295839) true).map Grid.toRows)
private def box30498_1_gram28_right : Option (Grid 12) := box30498_1_gram28_rightRows.map Grid.ofRows
private theorem box30498_1_gram28_right_eq : splitChild? row30498Orientation.signs box30498_1_gram28_run0 0 0 2 10 (-97738368295839) true = box30498_1_gram28_right := by decide +kernel

private def box30498_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram28_left.bind (run row30498Orientation.signs 27 0x507470a240515041541040bab4975497ba62b7627562b052405195b754b7b497b2a5b0a5b765b26576a275a265a250a2a082a072ba62))).map Grid.toRows)
private def box30498_1_gram29_run0 : Option (Grid 12) := box30498_1_gram29_run0Rows.map Grid.ofRows
private theorem box30498_1_gram29_run0_eq : (box30498_1_gram28_left.bind (run row30498Orientation.signs 27 0x507470a240515041541040bab4975497ba62b7627562b052405195b754b7b497b2a5b0a5b765b26576a275a265a250a2a082a072ba62)) = box30498_1_gram29_run0 := by decide +kernel

private theorem box30498_1_gram29_run : box30498_1_gram28_left.bind (run row30498Orientation.signs 27 0x507470a240515041541040bab4975497ba62b7627562b052405195b754b7b497b2a5b0a5b765b26576a275a265a250a2a082a072ba62) = box30498_1_gram29_run0 :=
  box30498_1_gram29_run0_eq

def box30498_1_gram29 : Tree 12 := .close 27 0x507470a240515041541040bab4975497ba62b7627562b052405195b754b7b497b2a5b0a5b765b26576a275a265a250a2a082a072ba62
private theorem box30498_1_gram29_checked : box30498_1_gram29.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box30498_1_gram29_run (by decide +kernel)

private def box30498_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram28_right.bind (run row30498Orientation.signs 21 0xa540541040ba5497b0a550a4b052405195b7b4975497ba75b765756295b7b76576a275a265a250a2a072))).map Grid.toRows)
private def box30498_1_gram30_run0 : Option (Grid 12) := box30498_1_gram30_run0Rows.map Grid.ofRows
private theorem box30498_1_gram30_run0_eq : (box30498_1_gram28_right.bind (run row30498Orientation.signs 21 0xa540541040ba5497b0a550a4b052405195b7b4975497ba75b765756295b7b76576a275a265a250a2a072)) = box30498_1_gram30_run0 := by decide +kernel

private theorem box30498_1_gram30_run : box30498_1_gram28_right.bind (run row30498Orientation.signs 21 0xa540541040ba5497b0a550a4b052405195b7b4975497ba75b765756295b7b76576a275a265a250a2a072) = box30498_1_gram30_run0 :=
  box30498_1_gram30_run0_eq

def box30498_1_gram30 : Tree 12 := .close 21 0xa540541040ba5497b0a550a4b052405195b7b4975497ba75b765756295b7b76576a275a265a250a2a072
private theorem box30498_1_gram30_checked : box30498_1_gram30.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box30498_1_gram30_run (by decide +kernel)

def box30498_1_gram28 : Tree 12 := .split 5 0x65a0b76250a8b7a5b2a5 2 10 (-97738368295839) box30498_1_gram29 box30498_1_gram30
private theorem box30498_1_gram28_checked : box30498_1_gram28.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram27_left = true :=
  Tree.checkToFrom_split_eq box30498_1_gram28_run box30498_1_gram28_left_eq box30498_1_gram28_right_eq box30498_1_gram29_checked box30498_1_gram30_checked

private def box30498_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram27_right.bind (run row30498Orientation.signs 32 0x54b995b7b497b4759574b7547542425154a02150541042a640a65041648040a684a56480541040a684a564808460541084a55041541040bab05240515041549740ba95b7b497ba62b762b05250a8b7a5b2a550a2))).map Grid.toRows)
private def box30498_1_gram31_run0 : Option (Grid 12) := box30498_1_gram31_run0Rows.map Grid.ofRows
private theorem box30498_1_gram31_run0_eq : (box30498_1_gram27_right.bind (run row30498Orientation.signs 32 0x54b995b7b497b4759574b7547542425154a02150541042a640a65041648040a684a56480541040a684a564808460541084a55041541040bab05240515041549740ba95b7b497ba62b762b05250a8b7a5b2a550a2)) = box30498_1_gram31_run0 := by decide +kernel

private def box30498_1_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram31_run0.bind (run row30498Orientation.signs 10 0x54b995b7b497b4759574b7547542425154a02150))).map Grid.toRows)
private def box30498_1_gram31_run32 : Option (Grid 12) := box30498_1_gram31_run32Rows.map Grid.ofRows
private theorem box30498_1_gram31_run32_eq : (box30498_1_gram31_run0.bind (run row30498Orientation.signs 10 0x54b995b7b497b4759574b7547542425154a02150)) = box30498_1_gram31_run32 := by decide +kernel

private theorem box30498_1_gram31_run : box30498_1_gram27_right.bind (run row30498Orientation.signs 42 0x54b995b7b497b4759574b7547542425154a02150541042a640a65041648040a684a56480541040a684a564808460541084a55041541040bab05240515041549740ba95b7b497ba62b762b05250a8b7a5b2a550a2) = box30498_1_gram31_run32 :=
  run_from_eq row30498Orientation.signs 32 10 0x54b995b7b497b4759574b7547542425154a02150541042a640a65041648040a684a56480541040a684a564808460541084a55041541040bab05240515041549740ba95b7b497ba62b762b05250a8b7a5b2a550a2 box30498_1_gram31_run0_eq (box30498_1_gram31_run32_eq)

def box30498_1_gram31 : Tree 12 := .close 42 0x54b995b7b497b4759574b7547542425154a02150541042a640a65041648040a684a56480541040a684a564808460541084a55041541040bab05240515041549740ba95b7b497ba62b762b05250a8b7a5b2a550a2
private theorem box30498_1_gram31_checked : box30498_1_gram31.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram27_right = true :=
  Tree.checkToFrom_close_eq box30498_1_gram31_run (by decide +kernel)

def box30498_1_gram27 : Tree 12 := .split 6 0xa072607270a676a2a082a072 5 10 (80025566347090) box30498_1_gram28 box30498_1_gram31
private theorem box30498_1_gram27_checked : box30498_1_gram27.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram26_left = true :=
  Tree.checkToFrom_split_eq box30498_1_gram27_run box30498_1_gram27_left_eq box30498_1_gram27_right_eq box30498_1_gram28_checked box30498_1_gram31_checked

private def box30498_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram26_right.bind (run row30498Orientation.signs 3 0xa072876276a2))).map Grid.toRows)
private def box30498_1_gram32_run0 : Option (Grid 12) := box30498_1_gram32_run0Rows.map Grid.ofRows
private theorem box30498_1_gram32_run0_eq : (box30498_1_gram26_right.bind (run row30498Orientation.signs 3 0xa072876276a2)) = box30498_1_gram32_run0 := by decide +kernel

private theorem box30498_1_gram32_run : box30498_1_gram26_right.bind (run row30498Orientation.signs 3 0xa072876276a2) = box30498_1_gram32_run0 :=
  box30498_1_gram32_run0_eq

private def box30498_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram32_run0 0 0 5 10 (80025566347090) false).map Grid.toRows)
private def box30498_1_gram32_left : Option (Grid 12) := box30498_1_gram32_leftRows.map Grid.ofRows
private theorem box30498_1_gram32_left_eq : splitChild? row30498Orientation.signs box30498_1_gram32_run0 0 0 5 10 (80025566347090) false = box30498_1_gram32_left := by decide +kernel

private def box30498_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram32_run0 0 0 5 10 (80025566347090) true).map Grid.toRows)
private def box30498_1_gram32_right : Option (Grid 12) := box30498_1_gram32_rightRows.map Grid.ofRows
private theorem box30498_1_gram32_right_eq : splitChild? row30498Orientation.signs box30498_1_gram32_run0 0 0 5 10 (80025566347090) true = box30498_1_gram32_right := by decide +kernel

private def box30498_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram32_left.bind (run row30498Orientation.signs 4 0x70a6a08265a782a5))).map Grid.toRows)
private def box30498_1_gram33_run0 : Option (Grid 12) := box30498_1_gram33_run0Rows.map Grid.ofRows
private theorem box30498_1_gram33_run0_eq : (box30498_1_gram32_left.bind (run row30498Orientation.signs 4 0x70a6a08265a782a5)) = box30498_1_gram33_run0 := by decide +kernel

private theorem box30498_1_gram33_run : box30498_1_gram32_left.bind (run row30498Orientation.signs 4 0x70a6a08265a782a5) = box30498_1_gram33_run0 :=
  box30498_1_gram33_run0_eq

private def box30498_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram33_run0 0 0 2 10 (-74007615705497) false).map Grid.toRows)
private def box30498_1_gram33_left : Option (Grid 12) := box30498_1_gram33_leftRows.map Grid.ofRows
private theorem box30498_1_gram33_left_eq : splitChild? row30498Orientation.signs box30498_1_gram33_run0 0 0 2 10 (-74007615705497) false = box30498_1_gram33_left := by decide +kernel

private def box30498_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram33_run0 0 0 2 10 (-74007615705497) true).map Grid.toRows)
private def box30498_1_gram33_right : Option (Grid 12) := box30498_1_gram33_rightRows.map Grid.ofRows
private theorem box30498_1_gram33_right_eq : splitChild? row30498Orientation.signs box30498_1_gram33_run0 0 0 2 10 (-74007615705497) true = box30498_1_gram33_right := by decide +kernel

private def box30498_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram33_left.bind (run row30498Orientation.signs 32 0x754154a0712021ba71a881a5a19440515041a120549740a5a9759175712095b754b7b497ba75b4754075b76587a250a2a082a072b76275622150b2a582a5b26576a265a270a250a2a082a072))).map Grid.toRows)
private def box30498_1_gram34_run0 : Option (Grid 12) := box30498_1_gram34_run0Rows.map Grid.ofRows
private theorem box30498_1_gram34_run0_eq : (box30498_1_gram33_left.bind (run row30498Orientation.signs 32 0x754154a0712021ba71a881a5a19440515041a120549740a5a9759175712095b754b7b497ba75b4754075b76587a250a2a082a072b76275622150b2a582a5b26576a265a270a250a2a082a072)) = box30498_1_gram34_run0 := by decide +kernel

private def box30498_1_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram34_run0.bind (run row30498Orientation.signs 6 0x754154a0712021ba71a881a5))).map Grid.toRows)
private def box30498_1_gram34_run32 : Option (Grid 12) := box30498_1_gram34_run32Rows.map Grid.ofRows
private theorem box30498_1_gram34_run32_eq : (box30498_1_gram34_run0.bind (run row30498Orientation.signs 6 0x754154a0712021ba71a881a5)) = box30498_1_gram34_run32 := by decide +kernel

private theorem box30498_1_gram34_run : box30498_1_gram33_left.bind (run row30498Orientation.signs 38 0x754154a0712021ba71a881a5a19440515041a120549740a5a9759175712095b754b7b497ba75b4754075b76587a250a2a082a072b76275622150b2a582a5b26576a265a270a250a2a082a072) = box30498_1_gram34_run32 :=
  run_from_eq row30498Orientation.signs 32 6 0x754154a0712021ba71a881a5a19440515041a120549740a5a9759175712095b754b7b497ba75b4754075b76587a250a2a082a072b76275622150b2a582a5b26576a265a270a250a2a082a072 box30498_1_gram34_run0_eq (box30498_1_gram34_run32_eq)

def box30498_1_gram34 : Tree 12 := .close 38 0x754154a0712021ba71a881a5a19440515041a120549740a5a9759175712095b754b7b497ba75b4754075b76587a250a2a082a072b76275622150b2a582a5b26576a265a270a250a2a082a072
private theorem box30498_1_gram34_checked : box30498_1_gram34.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box30498_1_gram34_run (by decide +kernel)

private def box30498_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram33_right.bind (run row30498Orientation.signs 27 0xa195917595a491a4a954a1545471712021a5a15454a15497a975a152a12095b7b76570a2a072b7627562215070a6b26576a265a250a2))).map Grid.toRows)
private def box30498_1_gram35_run0 : Option (Grid 12) := box30498_1_gram35_run0Rows.map Grid.ofRows
private theorem box30498_1_gram35_run0_eq : (box30498_1_gram33_right.bind (run row30498Orientation.signs 27 0xa195917595a491a4a954a1545471712021a5a15454a15497a975a152a12095b7b76570a2a072b7627562215070a6b26576a265a250a2)) = box30498_1_gram35_run0 := by decide +kernel

private theorem box30498_1_gram35_run : box30498_1_gram33_right.bind (run row30498Orientation.signs 27 0xa195917595a491a4a954a1545471712021a5a15454a15497a975a152a12095b7b76570a2a072b7627562215070a6b26576a265a250a2) = box30498_1_gram35_run0 :=
  box30498_1_gram35_run0_eq

def box30498_1_gram35 : Tree 12 := .close 27 0xa195917595a491a4a954a1545471712021a5a15454a15497a975a152a12095b7b76570a2a072b7627562215070a6b26576a265a250a2
private theorem box30498_1_gram35_checked : box30498_1_gram35.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box30498_1_gram35_run (by decide +kernel)

def box30498_1_gram33 : Tree 12 := .split 4 0x70a6a08265a782a5 2 10 (-74007615705497) box30498_1_gram34 box30498_1_gram35
private theorem box30498_1_gram33_checked : box30498_1_gram33.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box30498_1_gram33_run box30498_1_gram33_left_eq box30498_1_gram33_right_eq box30498_1_gram34_checked box30498_1_gram35_checked

private def box30498_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram32_right.bind (run row30498Orientation.signs 4 0x70a6a082b7a582a5))).map Grid.toRows)
private def box30498_1_gram36_run0 : Option (Grid 12) := box30498_1_gram36_run0Rows.map Grid.ofRows
private theorem box30498_1_gram36_run0_eq : (box30498_1_gram32_right.bind (run row30498Orientation.signs 4 0x70a6a082b7a582a5)) = box30498_1_gram36_run0 := by decide +kernel

private theorem box30498_1_gram36_run : box30498_1_gram32_right.bind (run row30498Orientation.signs 4 0x70a6a082b7a582a5) = box30498_1_gram36_run0 :=
  box30498_1_gram36_run0_eq

private def box30498_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram36_run0 0 0 2 10 (-74007615705497) false).map Grid.toRows)
private def box30498_1_gram36_left : Option (Grid 12) := box30498_1_gram36_leftRows.map Grid.ofRows
private theorem box30498_1_gram36_left_eq : splitChild? row30498Orientation.signs box30498_1_gram36_run0 0 0 2 10 (-74007615705497) false = box30498_1_gram36_left := by decide +kernel

private def box30498_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram36_run0 0 0 2 10 (-74007615705497) true).map Grid.toRows)
private def box30498_1_gram36_right : Option (Grid 12) := box30498_1_gram36_rightRows.map Grid.ofRows
private theorem box30498_1_gram36_right_eq : splitChild? row30498Orientation.signs box30498_1_gram36_run0 0 0 2 10 (-74007615705497) true = box30498_1_gram36_right := by decide +kernel

private def box30498_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram36_left.bind (run row30498Orientation.signs 32 0x541040a550a45471405150417120541040a650a464802150541084a540a55410504140a66480846084a54051549795b77562807387a286a265a250a2a0826082a0726072b76265a7b2a582a576a275a270a2a082a072))).map Grid.toRows)
private def box30498_1_gram37_run0 : Option (Grid 12) := box30498_1_gram37_run0Rows.map Grid.ofRows
private theorem box30498_1_gram37_run0_eq : (box30498_1_gram36_left.bind (run row30498Orientation.signs 32 0x541040a550a45471405150417120541040a650a464802150541084a540a55410504140a66480846084a54051549795b77562807387a286a265a250a2a0826082a0726072b76265a7b2a582a576a275a270a2a082a072)) = box30498_1_gram37_run0 := by decide +kernel

private def box30498_1_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram37_run0.bind (run row30498Orientation.signs 11 0x541040a550a45471405150417120541040a650a46480))).map Grid.toRows)
private def box30498_1_gram37_run32 : Option (Grid 12) := box30498_1_gram37_run32Rows.map Grid.ofRows
private theorem box30498_1_gram37_run32_eq : (box30498_1_gram37_run0.bind (run row30498Orientation.signs 11 0x541040a550a45471405150417120541040a650a46480)) = box30498_1_gram37_run32 := by decide +kernel

private theorem box30498_1_gram37_run : box30498_1_gram36_left.bind (run row30498Orientation.signs 43 0x541040a550a45471405150417120541040a650a464802150541084a540a55410504140a66480846084a54051549795b77562807387a286a265a250a2a0826082a0726072b76265a7b2a582a576a275a270a2a082a072) = box30498_1_gram37_run32 :=
  run_from_eq row30498Orientation.signs 32 11 0x541040a550a45471405150417120541040a650a464802150541084a540a55410504140a66480846084a54051549795b77562807387a286a265a250a2a0826082a0726072b76265a7b2a582a576a275a270a2a082a072 box30498_1_gram37_run0_eq (box30498_1_gram37_run32_eq)

def box30498_1_gram37 : Tree 12 := .close 43 0x541040a550a45471405150417120541040a650a464802150541084a540a55410504140a66480846084a54051549795b77562807387a286a265a250a2a0826082a0726072b76265a7b2a582a576a275a270a2a082a072
private theorem box30498_1_gram37_checked : box30498_1_gram37.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram36_left = true :=
  Tree.checkToFrom_close_eq box30498_1_gram37_run (by decide +kernel)

private def box30498_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram36_right.bind (run row30498Orientation.signs 10 0xa072b762b265807387a265a265a770a682a576a2))).map Grid.toRows)
private def box30498_1_gram38_run0 : Option (Grid 12) := box30498_1_gram38_run0Rows.map Grid.ofRows
private theorem box30498_1_gram38_run0_eq : (box30498_1_gram36_right.bind (run row30498Orientation.signs 10 0xa072b762b265807387a265a265a770a682a576a2)) = box30498_1_gram38_run0 := by decide +kernel

private theorem box30498_1_gram38_run : box30498_1_gram36_right.bind (run row30498Orientation.signs 10 0xa072b762b265807387a265a265a770a682a576a2) = box30498_1_gram38_run0 :=
  box30498_1_gram38_run0_eq

private def box30498_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram38_run0 0 0 5 10 (90916371699998) false).map Grid.toRows)
private def box30498_1_gram38_left : Option (Grid 12) := box30498_1_gram38_leftRows.map Grid.ofRows
private theorem box30498_1_gram38_left_eq : splitChild? row30498Orientation.signs box30498_1_gram38_run0 0 0 5 10 (90916371699998) false = box30498_1_gram38_left := by decide +kernel

private def box30498_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram38_run0 0 0 5 10 (90916371699998) true).map Grid.toRows)
private def box30498_1_gram38_right : Option (Grid 12) := box30498_1_gram38_rightRows.map Grid.ofRows
private theorem box30498_1_gram38_right_eq : splitChild? row30498Orientation.signs box30498_1_gram38_run0 0 0 5 10 (90916371699998) true = box30498_1_gram38_right := by decide +kernel

private def box30498_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram38_left.bind (run row30498Orientation.signs 21 0x50a4a08240515041549740a5807387a270a250a2a082756295b754b7b49782a54075b76575a265a250a2))).map Grid.toRows)
private def box30498_1_gram39_run0 : Option (Grid 12) := box30498_1_gram39_run0Rows.map Grid.ofRows
private theorem box30498_1_gram39_run0_eq : (box30498_1_gram38_left.bind (run row30498Orientation.signs 21 0x50a4a08240515041549740a5807387a270a250a2a082756295b754b7b49782a54075b76575a265a250a2)) = box30498_1_gram39_run0 := by decide +kernel

private theorem box30498_1_gram39_run : box30498_1_gram38_left.bind (run row30498Orientation.signs 21 0x50a4a08240515041549740a5807387a270a250a2a082756295b754b7b49782a54075b76575a265a250a2) = box30498_1_gram39_run0 :=
  box30498_1_gram39_run0_eq

def box30498_1_gram39 : Tree 12 := .close 21 0x50a4a08240515041549740a5807387a270a250a2a082756295b754b7b49782a54075b76575a265a250a2
private theorem box30498_1_gram39_checked : box30498_1_gram39.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box30498_1_gram39_run (by decide +kernel)

private def box30498_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram38_right.bind (run row30498Orientation.signs 26 0x50a4a08240515041541040bab4975497ba75807370a250a2a082b762b052405195b754b7b497b7a582a5b765b26575a265a250a2))).map Grid.toRows)
private def box30498_1_gram40_run0 : Option (Grid 12) := box30498_1_gram40_run0Rows.map Grid.ofRows
private theorem box30498_1_gram40_run0_eq : (box30498_1_gram38_right.bind (run row30498Orientation.signs 26 0x50a4a08240515041541040bab4975497ba75807370a250a2a082b762b052405195b754b7b497b7a582a5b765b26575a265a250a2)) = box30498_1_gram40_run0 := by decide +kernel

private theorem box30498_1_gram40_run : box30498_1_gram38_right.bind (run row30498Orientation.signs 26 0x50a4a08240515041541040bab4975497ba75807370a250a2a082b762b052405195b754b7b497b7a582a5b765b26575a265a250a2) = box30498_1_gram40_run0 :=
  box30498_1_gram40_run0_eq

def box30498_1_gram40 : Tree 12 := .close 26 0x50a4a08240515041541040bab4975497ba75807370a250a2a082b762b052405195b754b7b497b7a582a5b765b26575a265a250a2
private theorem box30498_1_gram40_checked : box30498_1_gram40.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box30498_1_gram40_run (by decide +kernel)

def box30498_1_gram38 : Tree 12 := .split 10 0xa072b762b265807387a265a265a770a682a576a2 5 10 (90916371699998) box30498_1_gram39 box30498_1_gram40
private theorem box30498_1_gram38_checked : box30498_1_gram38.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram36_right = true :=
  Tree.checkToFrom_split_eq box30498_1_gram38_run box30498_1_gram38_left_eq box30498_1_gram38_right_eq box30498_1_gram39_checked box30498_1_gram40_checked

def box30498_1_gram36 : Tree 12 := .split 4 0x70a6a082b7a582a5 2 10 (-74007615705497) box30498_1_gram37 box30498_1_gram38
private theorem box30498_1_gram36_checked : box30498_1_gram36.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram32_right = true :=
  Tree.checkToFrom_split_eq box30498_1_gram36_run box30498_1_gram36_left_eq box30498_1_gram36_right_eq box30498_1_gram37_checked box30498_1_gram38_checked

def box30498_1_gram32 : Tree 12 := .split 3 0xa072876276a2 5 10 (80025566347090) box30498_1_gram33 box30498_1_gram36
private theorem box30498_1_gram32_checked : box30498_1_gram32.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram26_right = true :=
  Tree.checkToFrom_split_eq box30498_1_gram32_run box30498_1_gram32_left_eq box30498_1_gram32_right_eq box30498_1_gram33_checked box30498_1_gram36_checked

def box30498_1_gram26 : Tree 12 := .split 0 0x0 2 10 (-85872992000668) box30498_1_gram27 box30498_1_gram32
private theorem box30498_1_gram26_checked : box30498_1_gram26.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box30498_1_gram26_run box30498_1_gram26_left_eq box30498_1_gram26_right_eq box30498_1_gram27_checked box30498_1_gram32_checked

def box30498_1_gram12 : Tree 12 := .split 1 0xa082 5 10 (58243955641273) box30498_1_gram13 box30498_1_gram26
private theorem box30498_1_gram12_checked : box30498_1_gram12.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box30498_1_gram12_run box30498_1_gram12_left_eq box30498_1_gram12_right_eq box30498_1_gram13_checked box30498_1_gram26_checked

private def box30498_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram11_right.bind (run row30498Orientation.signs 21 0x65a7a27676a2a27676a2a27676a2a27676a270a6a27676a250a2a082a27676a2876242a7a27676a2a062))).map Grid.toRows)
private def box30498_1_gram41_run0 : Option (Grid 12) := box30498_1_gram41_run0Rows.map Grid.ofRows
private theorem box30498_1_gram41_run0_eq : (box30498_1_gram11_right.bind (run row30498Orientation.signs 21 0x65a7a27676a2a27676a2a27676a2a27676a270a6a27676a250a2a082a27676a2876242a7a27676a2a062)) = box30498_1_gram41_run0 := by decide +kernel

private theorem box30498_1_gram41_run : box30498_1_gram11_right.bind (run row30498Orientation.signs 21 0x65a7a27676a2a27676a2a27676a2a27676a270a6a27676a250a2a082a27676a2876242a7a27676a2a062) = box30498_1_gram41_run0 :=
  box30498_1_gram41_run0_eq

private def box30498_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram41_run0 0 0 5 10 (58243955641273) false).map Grid.toRows)
private def box30498_1_gram41_left : Option (Grid 12) := box30498_1_gram41_leftRows.map Grid.ofRows
private theorem box30498_1_gram41_left_eq : splitChild? row30498Orientation.signs box30498_1_gram41_run0 0 0 5 10 (58243955641273) false = box30498_1_gram41_left := by decide +kernel

private def box30498_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram41_run0 0 0 5 10 (58243955641273) true).map Grid.toRows)
private def box30498_1_gram41_right : Option (Grid 12) := box30498_1_gram41_rightRows.map Grid.ofRows
private theorem box30498_1_gram41_right_eq : splitChild? row30498Orientation.signs box30498_1_gram41_run0 0 0 5 10 (58243955641273) true = box30498_1_gram41_right := by decide +kernel

private def box30498_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram41_left.bind (run row30498Orientation.signs 32 0xb794b75454a2b742425154b7b49774a542a5b475b765b26575625471b7617120b7a676a265a27562615254a12150a27676a265a270a250a2a082a15265a02150))).map Grid.toRows)
private def box30498_1_gram42_run0 : Option (Grid 12) := box30498_1_gram42_run0Rows.map Grid.ofRows
private theorem box30498_1_gram42_run0_eq : (box30498_1_gram41_left.bind (run row30498Orientation.signs 32 0xb794b75454a2b742425154b7b49774a542a5b475b765b26575625471b7617120b7a676a265a27562615254a12150a27676a265a270a250a2a082a15265a02150)) = box30498_1_gram42_run0 := by decide +kernel

private theorem box30498_1_gram42_run : box30498_1_gram41_left.bind (run row30498Orientation.signs 32 0xb794b75454a2b742425154b7b49774a542a5b475b765b26575625471b7617120b7a676a265a27562615254a12150a27676a265a270a250a2a082a15265a02150) = box30498_1_gram42_run0 :=
  box30498_1_gram42_run0_eq

def box30498_1_gram42 : Tree 12 := .close 32 0xb794b75454a2b742425154b7b49774a542a5b475b765b26575625471b7617120b7a676a265a27562615254a12150a27676a265a270a250a2a082a15265a02150
private theorem box30498_1_gram42_checked : box30498_1_gram42.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram41_left = true :=
  Tree.checkToFrom_close_eq box30498_1_gram42_run (by decide +kernel)

private def box30498_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram41_right.bind (run row30498Orientation.signs 13 0xa1207120b7a670a2ba6275622150b265807387a265a250a2a082))).map Grid.toRows)
private def box30498_1_gram43_run0 : Option (Grid 12) := box30498_1_gram43_run0Rows.map Grid.ofRows
private theorem box30498_1_gram43_run0_eq : (box30498_1_gram41_right.bind (run row30498Orientation.signs 13 0xa1207120b7a670a2ba6275622150b265807387a265a250a2a082)) = box30498_1_gram43_run0 := by decide +kernel

private theorem box30498_1_gram43_run : box30498_1_gram41_right.bind (run row30498Orientation.signs 13 0xa1207120b7a670a2ba6275622150b265807387a265a250a2a082) = box30498_1_gram43_run0 :=
  box30498_1_gram43_run0_eq

private def box30498_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram43_run0 0 0 5 10 (80025566347090) false).map Grid.toRows)
private def box30498_1_gram43_left : Option (Grid 12) := box30498_1_gram43_leftRows.map Grid.ofRows
private theorem box30498_1_gram43_left_eq : splitChild? row30498Orientation.signs box30498_1_gram43_run0 0 0 5 10 (80025566347090) false = box30498_1_gram43_left := by decide +kernel

private def box30498_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram43_run0 0 0 5 10 (80025566347090) true).map Grid.toRows)
private def box30498_1_gram43_right : Option (Grid 12) := box30498_1_gram43_rightRows.map Grid.ofRows
private theorem box30498_1_gram43_right_eq : splitChild? row30498Orientation.signs box30498_1_gram43_run0 0 0 5 10 (80025566347090) true = box30498_1_gram43_right := by decide +kernel

private def box30498_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram43_left.bind (run row30498Orientation.signs 6 0xa54154b7b497b76565a2a152))).map Grid.toRows)
private def box30498_1_gram44_run0 : Option (Grid 12) := box30498_1_gram44_run0Rows.map Grid.ofRows
private theorem box30498_1_gram44_run0_eq : (box30498_1_gram43_left.bind (run row30498Orientation.signs 6 0xa54154b7b497b76565a2a152)) = box30498_1_gram44_run0 := by decide +kernel

private theorem box30498_1_gram44_run : box30498_1_gram43_left.bind (run row30498Orientation.signs 6 0xa54154b7b497b76565a2a152) = box30498_1_gram44_run0 :=
  box30498_1_gram44_run0_eq

def box30498_1_gram44 : Tree 12 := .close 6 0xa54154b7b497b76565a2a152
private theorem box30498_1_gram44_checked : box30498_1_gram44.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram43_left = true :=
  Tree.checkToFrom_close_eq box30498_1_gram44_run (by decide +kernel)

private def box30498_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_gram43_right.bind (run row30498Orientation.signs 17 0x60b5b0a450a4a082ba62b052b471405154b7b49782a54075b765b26575a265a250a2))).map Grid.toRows)
private def box30498_1_gram45_run0 : Option (Grid 12) := box30498_1_gram45_run0Rows.map Grid.ofRows
private theorem box30498_1_gram45_run0_eq : (box30498_1_gram43_right.bind (run row30498Orientation.signs 17 0x60b5b0a450a4a082ba62b052b471405154b7b49782a54075b765b26575a265a250a2)) = box30498_1_gram45_run0 := by decide +kernel

private theorem box30498_1_gram45_run : box30498_1_gram43_right.bind (run row30498Orientation.signs 17 0x60b5b0a450a4a082ba62b052b471405154b7b49782a54075b765b26575a265a250a2) = box30498_1_gram45_run0 :=
  box30498_1_gram45_run0_eq

def box30498_1_gram45 : Tree 12 := .close 17 0x60b5b0a450a4a082ba62b052b471405154b7b49782a54075b765b26575a265a250a2
private theorem box30498_1_gram45_checked : box30498_1_gram45.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram43_right = true :=
  Tree.checkToFrom_close_eq box30498_1_gram45_run (by decide +kernel)

def box30498_1_gram43 : Tree 12 := .split 13 0xa1207120b7a670a2ba6275622150b265807387a265a250a2a082 5 10 (80025566347090) box30498_1_gram44 box30498_1_gram45
private theorem box30498_1_gram43_checked : box30498_1_gram43.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram41_right = true :=
  Tree.checkToFrom_split_eq box30498_1_gram43_run box30498_1_gram43_left_eq box30498_1_gram43_right_eq box30498_1_gram44_checked box30498_1_gram45_checked

def box30498_1_gram41 : Tree 12 := .split 21 0x65a7a27676a2a27676a2a27676a2a27676a270a6a27676a250a2a082a27676a2876242a7a27676a2a062 5 10 (58243955641273) box30498_1_gram42 box30498_1_gram43
private theorem box30498_1_gram41_checked : box30498_1_gram41.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box30498_1_gram41_run box30498_1_gram41_left_eq box30498_1_gram41_right_eq box30498_1_gram42_checked box30498_1_gram43_checked

def box30498_1_gram11 : Tree 12 := .split 0 0x0 2 10 (-62142239410325) box30498_1_gram12 box30498_1_gram41
theorem box30498_1_gram11_checked : box30498_1_gram11.checkToFrom row30498Orientation.signs (fun _ => false) box30498_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box30498_1_gram11_run box30498_1_gram11_left_eq box30498_1_gram11_right_eq box30498_1_gram12_checked box30498_1_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
