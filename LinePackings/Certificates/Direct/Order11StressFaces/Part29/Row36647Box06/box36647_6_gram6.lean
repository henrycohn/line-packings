module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram5_left.bind (run row36647Orientation.signs 8 0x65a23210a26565a231203210a26565a2a452a2654265216565a2312042a6a26521656194915465a2a45221a661a5a26542659564))).map Grid.toRows)
private def box36647_6_gram6_run0 : Option (Grid 11) := box36647_6_gram6_run0Rows.map Grid.ofRows
private theorem box36647_6_gram6_run0_eq : (box36647_6_gram5_left.bind (run row36647Orientation.signs 8 0x65a23210a26565a231203210a26565a2a452a2654265216565a2312042a6a26521656194915465a2a45221a661a5a26542659564)) = box36647_6_gram6_run0 := by decide +kernel

private def box36647_6_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram6_run0.bind (run row36647Orientation.signs 8 0x65a23210a26565a231203210a26565a2a452a2654265216565a2312042a6a26521656194))).map Grid.toRows)
private def box36647_6_gram6_run8 : Option (Grid 11) := box36647_6_gram6_run8Rows.map Grid.ofRows
private theorem box36647_6_gram6_run8_eq : (box36647_6_gram6_run0.bind (run row36647Orientation.signs 8 0x65a23210a26565a231203210a26565a2a452a2654265216565a2312042a6a26521656194)) = box36647_6_gram6_run8 := by decide +kernel

private def box36647_6_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram6_run8.bind (run row36647Orientation.signs 8 0x65a23210a26565a231203210a26565a2a452a265))).map Grid.toRows)
private def box36647_6_gram6_run16 : Option (Grid 11) := box36647_6_gram6_run16Rows.map Grid.ofRows
private theorem box36647_6_gram6_run16_eq : (box36647_6_gram6_run8.bind (run row36647Orientation.signs 8 0x65a23210a26565a231203210a26565a2a452a265)) = box36647_6_gram6_run16 := by decide +kernel

private def box36647_6_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram6_run16.bind (run row36647Orientation.signs 2 0x65a23210))).map Grid.toRows)
private def box36647_6_gram6_run24 : Option (Grid 11) := box36647_6_gram6_run24Rows.map Grid.ofRows
private theorem box36647_6_gram6_run24_eq : (box36647_6_gram6_run16.bind (run row36647Orientation.signs 2 0x65a23210)) = box36647_6_gram6_run24 := by decide +kernel

private theorem box36647_6_gram6_run : box36647_6_gram5_left.bind (run row36647Orientation.signs 26 0x65a23210a26565a231203210a26565a2a452a2654265216565a2312042a6a26521656194915465a2a45221a661a5a26542659564) = box36647_6_gram6_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x65a23210a26565a231203210a26565a2a452a2654265216565a2312042a6a26521656194915465a2a45221a661a5a26542659564 box36647_6_gram6_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x65a23210a26565a231203210a26565a2a452a2654265216565a2312042a6a26521656194 box36647_6_gram6_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x65a23210a26565a231203210a26565a2a452a265 box36647_6_gram6_run16_eq (box36647_6_gram6_run24_eq)))

private def box36647_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram6_run24 0 0 4 5 (19150761106380) false).map Grid.toRows)
private def box36647_6_gram6_left : Option (Grid 11) := box36647_6_gram6_leftRows.map Grid.ofRows
private theorem box36647_6_gram6_left_eq : splitChild? row36647Orientation.signs box36647_6_gram6_run24 0 0 4 5 (19150761106380) false = box36647_6_gram6_left := by decide +kernel

private def box36647_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram6_run24 0 0 4 5 (19150761106380) true).map Grid.toRows)
private def box36647_6_gram6_right : Option (Grid 11) := box36647_6_gram6_rightRows.map Grid.ofRows
private theorem box36647_6_gram6_right_eq : splitChild? row36647Orientation.signs box36647_6_gram6_run24 0 0 4 5 (19150761106380) true = box36647_6_gram6_right := by decide +kernel

private def box36647_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram6_left.bind (run row36647Orientation.signs 8 0x7692749292a67496a984a9647651a46542657154))).map Grid.toRows)
private def box36647_6_gram7_run0 : Option (Grid 11) := box36647_6_gram7_run0Rows.map Grid.ofRows
private theorem box36647_6_gram7_run0_eq : (box36647_6_gram6_left.bind (run row36647Orientation.signs 8 0x7692749292a67496a984a9647651a46542657154)) = box36647_6_gram7_run0 := by decide +kernel

private def box36647_6_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram7_run0.bind (run row36647Orientation.signs 2 0x76927492))).map Grid.toRows)
private def box36647_6_gram7_run8 : Option (Grid 11) := box36647_6_gram7_run8Rows.map Grid.ofRows
private theorem box36647_6_gram7_run8_eq : (box36647_6_gram7_run0.bind (run row36647Orientation.signs 2 0x76927492)) = box36647_6_gram7_run8 := by decide +kernel

private theorem box36647_6_gram7_run : box36647_6_gram6_left.bind (run row36647Orientation.signs 10 0x7692749292a67496a984a9647651a46542657154) = box36647_6_gram7_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x7692749292a67496a984a9647651a46542657154 box36647_6_gram7_run0_eq (box36647_6_gram7_run8_eq)

private def box36647_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram7_run8 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram7_left : Option (Grid 11) := box36647_6_gram7_leftRows.map Grid.ofRows
private theorem box36647_6_gram7_left_eq : splitChild? row36647Orientation.signs box36647_6_gram7_run8 0 0 4 6 (-171787356780043) false = box36647_6_gram7_left := by decide +kernel

private def box36647_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram7_run8 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram7_right : Option (Grid 11) := box36647_6_gram7_rightRows.map Grid.ofRows
private theorem box36647_6_gram7_right_eq : splitChild? row36647Orientation.signs box36647_6_gram7_run8 0 0 4 6 (-171787356780043) true = box36647_6_gram7_right := by decide +kernel

private def box36647_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram7_left.bind (run row36647Orientation.signs 8 0x80738792809270929842904182a992a6a984a96498647254915474924051502192a6a4654265216586a486946194a9649564))).map Grid.toRows)
private def box36647_6_gram8_run0 : Option (Grid 11) := box36647_6_gram8_run0Rows.map Grid.ofRows
private theorem box36647_6_gram8_run0_eq : (box36647_6_gram7_left.bind (run row36647Orientation.signs 8 0x80738792809270929842904182a992a6a984a96498647254915474924051502192a6a4654265216586a486946194a9649564)) = box36647_6_gram8_run0 := by decide +kernel

private def box36647_6_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram8_run0.bind (run row36647Orientation.signs 8 0x80738792809270929842904182a992a6a984a96498647254915474924051502192a6))).map Grid.toRows)
private def box36647_6_gram8_run8 : Option (Grid 11) := box36647_6_gram8_run8Rows.map Grid.ofRows
private theorem box36647_6_gram8_run8_eq : (box36647_6_gram8_run0.bind (run row36647Orientation.signs 8 0x80738792809270929842904182a992a6a984a96498647254915474924051502192a6)) = box36647_6_gram8_run8 := by decide +kernel

private def box36647_6_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram8_run8.bind (run row36647Orientation.signs 8 0x80738792809270929842904182a992a6a984))).map Grid.toRows)
private def box36647_6_gram8_run16 : Option (Grid 11) := box36647_6_gram8_run16Rows.map Grid.ofRows
private theorem box36647_6_gram8_run16_eq : (box36647_6_gram8_run8.bind (run row36647Orientation.signs 8 0x80738792809270929842904182a992a6a984)) = box36647_6_gram8_run16 := by decide +kernel

private def box36647_6_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram8_run16.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_6_gram8_run24 : Option (Grid 11) := box36647_6_gram8_run24Rows.map Grid.ofRows
private theorem box36647_6_gram8_run24_eq : (box36647_6_gram8_run16.bind (run row36647Orientation.signs 1 0x8073)) = box36647_6_gram8_run24 := by decide +kernel

private theorem box36647_6_gram8_run : box36647_6_gram7_left.bind (run row36647Orientation.signs 25 0x80738792809270929842904182a992a6a984a96498647254915474924051502192a6a4654265216586a486946194a9649564) = box36647_6_gram8_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x80738792809270929842904182a992a6a984a96498647254915474924051502192a6a4654265216586a486946194a9649564 box36647_6_gram8_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x80738792809270929842904182a992a6a984a96498647254915474924051502192a6 box36647_6_gram8_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x80738792809270929842904182a992a6a984 box36647_6_gram8_run16_eq (box36647_6_gram8_run24_eq)))

def box36647_6_gram8 : Tree 11 := .close 25 0x80738792809270929842904182a992a6a984a96498647254915474924051502192a6a4654265216586a486946194a9649564
private theorem box36647_6_gram8_checked : box36647_6_gram8.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram8_run (by decide +kernel)

private def box36647_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram7_right.bind (run row36647Orientation.signs 8 0x907595745074708380737492809298428742904182a992a674967694a984a964986476547254915486a140515021749682a5a465426521658194619498649564856491647654))).map Grid.toRows)
private def box36647_6_gram9_run0 : Option (Grid 11) := box36647_6_gram9_run0Rows.map Grid.ofRows
private theorem box36647_6_gram9_run0_eq : (box36647_6_gram7_right.bind (run row36647Orientation.signs 8 0x907595745074708380737492809298428742904182a992a674967694a984a964986476547254915486a140515021749682a5a465426521658194619498649564856491647654)) = box36647_6_gram9_run0 := by decide +kernel

private def box36647_6_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram9_run0.bind (run row36647Orientation.signs 8 0x907595745074708380737492809298428742904182a992a674967694a984a964986476547254915486a140515021749682a5a4654265))).map Grid.toRows)
private def box36647_6_gram9_run8 : Option (Grid 11) := box36647_6_gram9_run8Rows.map Grid.ofRows
private theorem box36647_6_gram9_run8_eq : (box36647_6_gram9_run0.bind (run row36647Orientation.signs 8 0x907595745074708380737492809298428742904182a992a674967694a984a964986476547254915486a140515021749682a5a4654265)) = box36647_6_gram9_run8 := by decide +kernel

private def box36647_6_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram9_run8.bind (run row36647Orientation.signs 8 0x907595745074708380737492809298428742904182a992a674967694a984a964986476547254))).map Grid.toRows)
private def box36647_6_gram9_run16 : Option (Grid 11) := box36647_6_gram9_run16Rows.map Grid.ofRows
private theorem box36647_6_gram9_run16_eq : (box36647_6_gram9_run8.bind (run row36647Orientation.signs 8 0x907595745074708380737492809298428742904182a992a674967694a984a964986476547254)) = box36647_6_gram9_run16 := by decide +kernel

private def box36647_6_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram9_run16.bind (run row36647Orientation.signs 8 0x907595745074708380737492809298428742904182a9))).map Grid.toRows)
private def box36647_6_gram9_run24 : Option (Grid 11) := box36647_6_gram9_run24Rows.map Grid.ofRows
private theorem box36647_6_gram9_run24_eq : (box36647_6_gram9_run16.bind (run row36647Orientation.signs 8 0x907595745074708380737492809298428742904182a9)) = box36647_6_gram9_run24 := by decide +kernel

private def box36647_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram9_run24.bind (run row36647Orientation.signs 3 0x907595745074))).map Grid.toRows)
private def box36647_6_gram9_run32 : Option (Grid 11) := box36647_6_gram9_run32Rows.map Grid.ofRows
private theorem box36647_6_gram9_run32_eq : (box36647_6_gram9_run24.bind (run row36647Orientation.signs 3 0x907595745074)) = box36647_6_gram9_run32 := by decide +kernel

private theorem box36647_6_gram9_run : box36647_6_gram7_right.bind (run row36647Orientation.signs 35 0x907595745074708380737492809298428742904182a992a674967694a984a964986476547254915486a140515021749682a5a465426521658194619498649564856491647654) = box36647_6_gram9_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x907595745074708380737492809298428742904182a992a674967694a984a964986476547254915486a140515021749682a5a465426521658194619498649564856491647654 box36647_6_gram9_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x907595745074708380737492809298428742904182a992a674967694a984a964986476547254915486a140515021749682a5a4654265 box36647_6_gram9_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x907595745074708380737492809298428742904182a992a674967694a984a964986476547254 box36647_6_gram9_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x907595745074708380737492809298428742904182a9 box36647_6_gram9_run24_eq (box36647_6_gram9_run32_eq))))

def box36647_6_gram9 : Tree 11 := .close 35 0x907595745074708380737492809298428742904182a992a674967694a984a964986476547254915486a140515021749682a5a465426521658194619498649564856491647654
private theorem box36647_6_gram9_checked : box36647_6_gram9.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram9_run (by decide +kernel)

def box36647_6_gram7 : Tree 11 := .split 10 0x7692749292a67496a984a9647651a46542657154 4 6 (-171787356780043) box36647_6_gram8 box36647_6_gram9
private theorem box36647_6_gram7_checked : box36647_6_gram7.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram7_run box36647_6_gram7_left_eq box36647_6_gram7_right_eq box36647_6_gram8_checked box36647_6_gram9_checked

private def box36647_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram6_right.bind (run row36647Orientation.signs 3 0x915495644251))).map Grid.toRows)
private def box36647_6_gram10_run0 : Option (Grid 11) := box36647_6_gram10_run0Rows.map Grid.ofRows
private theorem box36647_6_gram10_run0_eq : (box36647_6_gram6_right.bind (run row36647Orientation.signs 3 0x915495644251)) = box36647_6_gram10_run0 := by decide +kernel

private theorem box36647_6_gram10_run : box36647_6_gram6_right.bind (run row36647Orientation.signs 3 0x915495644251) = box36647_6_gram10_run0 :=
  box36647_6_gram10_run0_eq

private def box36647_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram10_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram10_left : Option (Grid 11) := box36647_6_gram10_leftRows.map Grid.ofRows
private theorem box36647_6_gram10_left_eq : splitChild? row36647Orientation.signs box36647_6_gram10_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram10_left := by decide +kernel

private def box36647_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram10_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram10_right : Option (Grid 11) := box36647_6_gram10_rightRows.map Grid.ofRows
private theorem box36647_6_gram10_right_eq : splitChild? row36647Orientation.signs box36647_6_gram10_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram10_right := by decide +kernel

private def box36647_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram10_left.bind (run row36647Orientation.signs 8 0x7254749285a686547254749290a1904185a686a4a964856492549154a0626052405150217495a46542652165869461949564))).map Grid.toRows)
private def box36647_6_gram11_run0 : Option (Grid 11) := box36647_6_gram11_run0Rows.map Grid.ofRows
private theorem box36647_6_gram11_run0_eq : (box36647_6_gram10_left.bind (run row36647Orientation.signs 8 0x7254749285a686547254749290a1904185a686a4a964856492549154a0626052405150217495a46542652165869461949564)) = box36647_6_gram11_run0 := by decide +kernel

private def box36647_6_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram11_run0.bind (run row36647Orientation.signs 8 0x7254749285a686547254749290a1904185a686a4a964856492549154a06260524051))).map Grid.toRows)
private def box36647_6_gram11_run8 : Option (Grid 11) := box36647_6_gram11_run8Rows.map Grid.ofRows
private theorem box36647_6_gram11_run8_eq : (box36647_6_gram11_run0.bind (run row36647Orientation.signs 8 0x7254749285a686547254749290a1904185a686a4a964856492549154a06260524051)) = box36647_6_gram11_run8 := by decide +kernel

private def box36647_6_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram11_run8.bind (run row36647Orientation.signs 8 0x7254749285a686547254749290a1904185a6))).map Grid.toRows)
private def box36647_6_gram11_run16 : Option (Grid 11) := box36647_6_gram11_run16Rows.map Grid.ofRows
private theorem box36647_6_gram11_run16_eq : (box36647_6_gram11_run8.bind (run row36647Orientation.signs 8 0x7254749285a686547254749290a1904185a6)) = box36647_6_gram11_run16 := by decide +kernel

private def box36647_6_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram11_run16.bind (run row36647Orientation.signs 1 0x7254))).map Grid.toRows)
private def box36647_6_gram11_run24 : Option (Grid 11) := box36647_6_gram11_run24Rows.map Grid.ofRows
private theorem box36647_6_gram11_run24_eq : (box36647_6_gram11_run16.bind (run row36647Orientation.signs 1 0x7254)) = box36647_6_gram11_run24 := by decide +kernel

private theorem box36647_6_gram11_run : box36647_6_gram10_left.bind (run row36647Orientation.signs 25 0x7254749285a686547254749290a1904185a686a4a964856492549154a0626052405150217495a46542652165869461949564) = box36647_6_gram11_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x7254749285a686547254749290a1904185a686a4a964856492549154a0626052405150217495a46542652165869461949564 box36647_6_gram11_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x7254749285a686547254749290a1904185a686a4a964856492549154a06260524051 box36647_6_gram11_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x7254749285a686547254749290a1904185a6 box36647_6_gram11_run16_eq (box36647_6_gram11_run24_eq)))

private def box36647_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram11_run24 0 0 4 5 (31870477412518) false).map Grid.toRows)
private def box36647_6_gram11_left : Option (Grid 11) := box36647_6_gram11_leftRows.map Grid.ofRows
private theorem box36647_6_gram11_left_eq : splitChild? row36647Orientation.signs box36647_6_gram11_run24 0 0 4 5 (31870477412518) false = box36647_6_gram11_left := by decide +kernel

private def box36647_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram11_run24 0 0 4 5 (31870477412518) true).map Grid.toRows)
private def box36647_6_gram11_right : Option (Grid 11) := box36647_6_gram11_rightRows.map Grid.ofRows
private theorem box36647_6_gram11_right_eq : splitChild? row36647Orientation.signs box36647_6_gram11_run24 0 0 4 5 (31870477412518) true = box36647_6_gram11_right := by decide +kernel

private def box36647_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram11_left.bind (run row36647Orientation.signs 8 0x107550747154705470834083807387927492809243729072984290a192a682a6a984a96486547254708382737492874280a985a682a67496a46542657694986486547654925472547492))).map Grid.toRows)
private def box36647_6_gram12_run0 : Option (Grid 11) := box36647_6_gram12_run0Rows.map Grid.ofRows
private theorem box36647_6_gram12_run0_eq : (box36647_6_gram11_left.bind (run row36647Orientation.signs 8 0x107550747154705470834083807387927492809243729072984290a192a682a6a984a96486547254708382737492874280a985a682a67496a46542657694986486547654925472547492)) = box36647_6_gram12_run0 := by decide +kernel

private def box36647_6_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram12_run0.bind (run row36647Orientation.signs 8 0x107550747154705470834083807387927492809243729072984290a192a682a6a984a96486547254708382737492874280a985a682a67496a465))).map Grid.toRows)
private def box36647_6_gram12_run8 : Option (Grid 11) := box36647_6_gram12_run8Rows.map Grid.ofRows
private theorem box36647_6_gram12_run8_eq : (box36647_6_gram12_run0.bind (run row36647Orientation.signs 8 0x107550747154705470834083807387927492809243729072984290a192a682a6a984a96486547254708382737492874280a985a682a67496a465)) = box36647_6_gram12_run8 := by decide +kernel

private def box36647_6_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram12_run8.bind (run row36647Orientation.signs 8 0x107550747154705470834083807387927492809243729072984290a192a682a6a984a964865472547083))).map Grid.toRows)
private def box36647_6_gram12_run16 : Option (Grid 11) := box36647_6_gram12_run16Rows.map Grid.ofRows
private theorem box36647_6_gram12_run16_eq : (box36647_6_gram12_run8.bind (run row36647Orientation.signs 8 0x107550747154705470834083807387927492809243729072984290a192a682a6a984a964865472547083)) = box36647_6_gram12_run16 := by decide +kernel

private def box36647_6_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram12_run16.bind (run row36647Orientation.signs 8 0x1075507471547054708340838073879274928092437290729842))).map Grid.toRows)
private def box36647_6_gram12_run24 : Option (Grid 11) := box36647_6_gram12_run24Rows.map Grid.ofRows
private theorem box36647_6_gram12_run24_eq : (box36647_6_gram12_run16.bind (run row36647Orientation.signs 8 0x1075507471547054708340838073879274928092437290729842)) = box36647_6_gram12_run24 := by decide +kernel

private def box36647_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram12_run24.bind (run row36647Orientation.signs 5 0x10755074715470547083))).map Grid.toRows)
private def box36647_6_gram12_run32 : Option (Grid 11) := box36647_6_gram12_run32Rows.map Grid.ofRows
private theorem box36647_6_gram12_run32_eq : (box36647_6_gram12_run24.bind (run row36647Orientation.signs 5 0x10755074715470547083)) = box36647_6_gram12_run32 := by decide +kernel

private theorem box36647_6_gram12_run : box36647_6_gram11_left.bind (run row36647Orientation.signs 37 0x107550747154705470834083807387927492809243729072984290a192a682a6a984a96486547254708382737492874280a985a682a67496a46542657694986486547654925472547492) = box36647_6_gram12_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x107550747154705470834083807387927492809243729072984290a192a682a6a984a96486547254708382737492874280a985a682a67496a46542657694986486547654925472547492 box36647_6_gram12_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x107550747154705470834083807387927492809243729072984290a192a682a6a984a96486547254708382737492874280a985a682a67496a465 box36647_6_gram12_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x107550747154705470834083807387927492809243729072984290a192a682a6a984a964865472547083 box36647_6_gram12_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x1075507471547054708340838073879274928092437290729842 box36647_6_gram12_run24_eq (box36647_6_gram12_run32_eq))))

def box36647_6_gram12 : Tree 11 := .close 37 0x107550747154705470834083807387927492809243729072984290a192a682a6a984a96486547254708382737492874280a985a682a67496a46542657694986486547654925472547492
private theorem box36647_6_gram12_checked : box36647_6_gram12.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram12_run (by decide +kernel)

private def box36647_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram11_right.bind (run row36647Orientation.signs 8 0x50a8a098509770838073809290729842874270a1a75182a69276a7657694765472547154708382737492874290a180a974967694a9649864865476549254725482737492a0626052874290a1502185a682a67496a4654265a16521657694956486547654925472549154615474924251))).map Grid.toRows)
private def box36647_6_gram13_run0 : Option (Grid 11) := box36647_6_gram13_run0Rows.map Grid.ofRows
private theorem box36647_6_gram13_run0_eq : (box36647_6_gram11_right.bind (run row36647Orientation.signs 8 0x50a8a098509770838073809290729842874270a1a75182a69276a7657694765472547154708382737492874290a180a974967694a9649864865476549254725482737492a0626052874290a1502185a682a67496a4654265a16521657694956486547654925472549154615474924251)) = box36647_6_gram13_run0 := by decide +kernel

private def box36647_6_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram13_run0.bind (run row36647Orientation.signs 8 0x50a8a098509770838073809290729842874270a1a75182a69276a7657694765472547154708382737492874290a180a974967694a9649864865476549254725482737492a0626052874290a1502185a682a67496a4654265a165216576949564))).map Grid.toRows)
private def box36647_6_gram13_run8 : Option (Grid 11) := box36647_6_gram13_run8Rows.map Grid.ofRows
private theorem box36647_6_gram13_run8_eq : (box36647_6_gram13_run0.bind (run row36647Orientation.signs 8 0x50a8a098509770838073809290729842874270a1a75182a69276a7657694765472547154708382737492874290a180a974967694a9649864865476549254725482737492a0626052874290a1502185a682a67496a4654265a165216576949564)) = box36647_6_gram13_run8 := by decide +kernel

private def box36647_6_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram13_run8.bind (run row36647Orientation.signs 8 0x50a8a098509770838073809290729842874270a1a75182a69276a7657694765472547154708382737492874290a180a974967694a9649864865476549254725482737492a0626052874290a1502185a6))).map Grid.toRows)
private def box36647_6_gram13_run16 : Option (Grid 11) := box36647_6_gram13_run16Rows.map Grid.ofRows
private theorem box36647_6_gram13_run16_eq : (box36647_6_gram13_run8.bind (run row36647Orientation.signs 8 0x50a8a098509770838073809290729842874270a1a75182a69276a7657694765472547154708382737492874290a180a974967694a9649864865476549254725482737492a0626052874290a1502185a6)) = box36647_6_gram13_run16 := by decide +kernel

private def box36647_6_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram13_run16.bind (run row36647Orientation.signs 8 0x50a8a098509770838073809290729842874270a1a75182a69276a7657694765472547154708382737492874290a180a974967694a96498648654765492547254))).map Grid.toRows)
private def box36647_6_gram13_run24 : Option (Grid 11) := box36647_6_gram13_run24Rows.map Grid.ofRows
private theorem box36647_6_gram13_run24_eq : (box36647_6_gram13_run16.bind (run row36647Orientation.signs 8 0x50a8a098509770838073809290729842874270a1a75182a69276a7657694765472547154708382737492874290a180a974967694a96498648654765492547254)) = box36647_6_gram13_run24 := by decide +kernel

private def box36647_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram13_run24.bind (run row36647Orientation.signs 8 0x50a8a098509770838073809290729842874270a1a75182a69276a7657694765472547154708382737492874290a180a9))).map Grid.toRows)
private def box36647_6_gram13_run32 : Option (Grid 11) := box36647_6_gram13_run32Rows.map Grid.ofRows
private theorem box36647_6_gram13_run32_eq : (box36647_6_gram13_run24.bind (run row36647Orientation.signs 8 0x50a8a098509770838073809290729842874270a1a75182a69276a7657694765472547154708382737492874290a180a9)) = box36647_6_gram13_run32 := by decide +kernel

private def box36647_6_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram13_run32.bind (run row36647Orientation.signs 8 0x50a8a098509770838073809290729842874270a1a75182a69276a76576947654))).map Grid.toRows)
private def box36647_6_gram13_run40 : Option (Grid 11) := box36647_6_gram13_run40Rows.map Grid.ofRows
private theorem box36647_6_gram13_run40_eq : (box36647_6_gram13_run32.bind (run row36647Orientation.signs 8 0x50a8a098509770838073809290729842874270a1a75182a69276a76576947654)) = box36647_6_gram13_run40 := by decide +kernel

private def box36647_6_gram13_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram13_run40.bind (run row36647Orientation.signs 8 0x50a8a098509770838073809290729842))).map Grid.toRows)
private def box36647_6_gram13_run48 : Option (Grid 11) := box36647_6_gram13_run48Rows.map Grid.ofRows
private theorem box36647_6_gram13_run48_eq : (box36647_6_gram13_run40.bind (run row36647Orientation.signs 8 0x50a8a098509770838073809290729842)) = box36647_6_gram13_run48 := by decide +kernel

private theorem box36647_6_gram13_run : box36647_6_gram11_right.bind (run row36647Orientation.signs 56 0x50a8a098509770838073809290729842874270a1a75182a69276a7657694765472547154708382737492874290a180a974967694a9649864865476549254725482737492a0626052874290a1502185a682a67496a4654265a16521657694956486547654925472549154615474924251) = box36647_6_gram13_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x50a8a098509770838073809290729842874270a1a75182a69276a7657694765472547154708382737492874290a180a974967694a9649864865476549254725482737492a0626052874290a1502185a682a67496a4654265a16521657694956486547654925472549154615474924251 box36647_6_gram13_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x50a8a098509770838073809290729842874270a1a75182a69276a7657694765472547154708382737492874290a180a974967694a9649864865476549254725482737492a0626052874290a1502185a682a67496a4654265a165216576949564 box36647_6_gram13_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x50a8a098509770838073809290729842874270a1a75182a69276a7657694765472547154708382737492874290a180a974967694a9649864865476549254725482737492a0626052874290a1502185a6 box36647_6_gram13_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x50a8a098509770838073809290729842874270a1a75182a69276a7657694765472547154708382737492874290a180a974967694a96498648654765492547254 box36647_6_gram13_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x50a8a098509770838073809290729842874270a1a75182a69276a7657694765472547154708382737492874290a180a9 box36647_6_gram13_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x50a8a098509770838073809290729842874270a1a75182a69276a76576947654 box36647_6_gram13_run40_eq (box36647_6_gram13_run48_eq))))))

def box36647_6_gram13 : Tree 11 := .close 56 0x50a8a098509770838073809290729842874270a1a75182a69276a7657694765472547154708382737492874290a180a974967694a9649864865476549254725482737492a0626052874290a1502185a682a67496a4654265a16521657694956486547654925472549154615474924251
private theorem box36647_6_gram13_checked : box36647_6_gram13.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram13_run (by decide +kernel)

def box36647_6_gram11 : Tree 11 := .split 25 0x7254749285a686547254749290a1904185a686a4a964856492549154a0626052405150217495a46542652165869461949564 4 5 (31870477412518) box36647_6_gram12 box36647_6_gram13
private theorem box36647_6_gram11_checked : box36647_6_gram11.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram11_run box36647_6_gram11_left_eq box36647_6_gram11_right_eq box36647_6_gram12_checked box36647_6_gram13_checked

private def box36647_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram10_right.bind (run row36647Orientation.signs 8 0x72107154708380737492874270a182a980a974969286a765765472547154827376927492a0628742904182a97496a964986476549254725476927492605286a1925160514051502182a5a46542652165819461949864956485649164))).map Grid.toRows)
private def box36647_6_gram14_run0 : Option (Grid 11) := box36647_6_gram14_run0Rows.map Grid.ofRows
private theorem box36647_6_gram14_run0_eq : (box36647_6_gram10_right.bind (run row36647Orientation.signs 8 0x72107154708380737492874270a182a980a974969286a765765472547154827376927492a0628742904182a97496a964986476549254725476927492605286a1925160514051502182a5a46542652165819461949864956485649164)) = box36647_6_gram14_run0 := by decide +kernel

private def box36647_6_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram14_run0.bind (run row36647Orientation.signs 8 0x72107154708380737492874270a182a980a974969286a765765472547154827376927492a0628742904182a97496a964986476549254725476927492605286a1925160514051502182a5a465))).map Grid.toRows)
private def box36647_6_gram14_run8 : Option (Grid 11) := box36647_6_gram14_run8Rows.map Grid.ofRows
private theorem box36647_6_gram14_run8_eq : (box36647_6_gram14_run0.bind (run row36647Orientation.signs 8 0x72107154708380737492874270a182a980a974969286a765765472547154827376927492a0628742904182a97496a964986476549254725476927492605286a1925160514051502182a5a465)) = box36647_6_gram14_run8 := by decide +kernel

private def box36647_6_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram14_run8.bind (run row36647Orientation.signs 8 0x72107154708380737492874270a182a980a974969286a765765472547154827376927492a0628742904182a97496a964986476549254725476927492))).map Grid.toRows)
private def box36647_6_gram14_run16 : Option (Grid 11) := box36647_6_gram14_run16Rows.map Grid.ofRows
private theorem box36647_6_gram14_run16_eq : (box36647_6_gram14_run8.bind (run row36647Orientation.signs 8 0x72107154708380737492874270a182a980a974969286a765765472547154827376927492a0628742904182a97496a964986476549254725476927492)) = box36647_6_gram14_run16 := by decide +kernel

private def box36647_6_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram14_run16.bind (run row36647Orientation.signs 8 0x72107154708380737492874270a182a980a974969286a765765472547154827376927492a0628742904182a9))).map Grid.toRows)
private def box36647_6_gram14_run24 : Option (Grid 11) := box36647_6_gram14_run24Rows.map Grid.ofRows
private theorem box36647_6_gram14_run24_eq : (box36647_6_gram14_run16.bind (run row36647Orientation.signs 8 0x72107154708380737492874270a182a980a974969286a765765472547154827376927492a0628742904182a9)) = box36647_6_gram14_run24 := by decide +kernel

private def box36647_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram14_run24.bind (run row36647Orientation.signs 8 0x72107154708380737492874270a182a980a974969286a76576547254))).map Grid.toRows)
private def box36647_6_gram14_run32 : Option (Grid 11) := box36647_6_gram14_run32Rows.map Grid.ofRows
private theorem box36647_6_gram14_run32_eq : (box36647_6_gram14_run24.bind (run row36647Orientation.signs 8 0x72107154708380737492874270a182a980a974969286a76576547254)) = box36647_6_gram14_run32 := by decide +kernel

private def box36647_6_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram14_run32.bind (run row36647Orientation.signs 6 0x721071547083807374928742))).map Grid.toRows)
private def box36647_6_gram14_run40 : Option (Grid 11) := box36647_6_gram14_run40Rows.map Grid.ofRows
private theorem box36647_6_gram14_run40_eq : (box36647_6_gram14_run32.bind (run row36647Orientation.signs 6 0x721071547083807374928742)) = box36647_6_gram14_run40 := by decide +kernel

private theorem box36647_6_gram14_run : box36647_6_gram10_right.bind (run row36647Orientation.signs 46 0x72107154708380737492874270a182a980a974969286a765765472547154827376927492a0628742904182a97496a964986476549254725476927492605286a1925160514051502182a5a46542652165819461949864956485649164) = box36647_6_gram14_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x72107154708380737492874270a182a980a974969286a765765472547154827376927492a0628742904182a97496a964986476549254725476927492605286a1925160514051502182a5a46542652165819461949864956485649164 box36647_6_gram14_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x72107154708380737492874270a182a980a974969286a765765472547154827376927492a0628742904182a97496a964986476549254725476927492605286a1925160514051502182a5a465 box36647_6_gram14_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x72107154708380737492874270a182a980a974969286a765765472547154827376927492a0628742904182a97496a964986476549254725476927492 box36647_6_gram14_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x72107154708380737492874270a182a980a974969286a765765472547154827376927492a0628742904182a9 box36647_6_gram14_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x72107154708380737492874270a182a980a974969286a76576547254 box36647_6_gram14_run32_eq (box36647_6_gram14_run40_eq)))))

def box36647_6_gram14 : Tree 11 := .close 46 0x72107154708380737492874270a182a980a974969286a765765472547154827376927492a0628742904182a97496a964986476549254725476927492605286a1925160514051502182a5a46542652165819461949864956485649164
private theorem box36647_6_gram14_checked : box36647_6_gram14.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram14_run (by decide +kernel)

def box36647_6_gram10 : Tree 11 := .split 3 0x915495644251 4 6 (-171787356780043) box36647_6_gram11 box36647_6_gram14
private theorem box36647_6_gram10_checked : box36647_6_gram10.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram10_run box36647_6_gram10_left_eq box36647_6_gram10_right_eq box36647_6_gram11_checked box36647_6_gram14_checked

def box36647_6_gram6 : Tree 11 := .split 26 0x65a23210a26565a231203210a26565a2a452a2654265216565a2312042a6a26521656194915465a2a45221a661a5a26542659564 4 5 (19150761106380) box36647_6_gram7 box36647_6_gram10
theorem box36647_6_gram6_checked : box36647_6_gram6.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram6_run box36647_6_gram6_left_eq box36647_6_gram6_right_eq box36647_6_gram7_checked box36647_6_gram10_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
