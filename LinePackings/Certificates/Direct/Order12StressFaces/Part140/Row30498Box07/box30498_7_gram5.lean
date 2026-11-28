module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box07.Bounds

/-! # Gram checks for row 30498 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram4_left.bind (run row30498Orientation.signs 1 0xa154))).map Grid.toRows)
private def box30498_7_gram5_run0 : Option (Grid 12) := box30498_7_gram5_run0Rows.map Grid.ofRows
private theorem box30498_7_gram5_run0_eq : (box30498_7_gram4_left.bind (run row30498Orientation.signs 1 0xa154)) = box30498_7_gram5_run0 := by decide +kernel

private theorem box30498_7_gram5_run : box30498_7_gram4_left.bind (run row30498Orientation.signs 1 0xa154) = box30498_7_gram5_run0 :=
  box30498_7_gram5_run0_eq

private def box30498_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram5_run0 0 0 2 10 (-90745389818229) false).map Grid.toRows)
private def box30498_7_gram5_left : Option (Grid 12) := box30498_7_gram5_leftRows.map Grid.ofRows
private theorem box30498_7_gram5_left_eq : splitChild? row30498Orientation.signs box30498_7_gram5_run0 0 0 2 10 (-90745389818229) false = box30498_7_gram5_left := by decide +kernel

private def box30498_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram5_run0 0 0 2 10 (-90745389818229) true).map Grid.toRows)
private def box30498_7_gram5_right : Option (Grid 12) := box30498_7_gram5_rightRows.map Grid.ofRows
private theorem box30498_7_gram5_right_eq : splitChild? row30498Orientation.signs box30498_7_gram5_run0 0 0 2 10 (-90745389818229) true = box30498_7_gram5_right := by decide +kernel

private def box30498_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram5_left.bind (run row30498Orientation.signs 9 0x756265a265a050a2a07270a676a2a082a072))).map Grid.toRows)
private def box30498_7_gram6_run0 : Option (Grid 12) := box30498_7_gram6_run0Rows.map Grid.ofRows
private theorem box30498_7_gram6_run0_eq : (box30498_7_gram5_left.bind (run row30498Orientation.signs 9 0x756265a265a050a2a07270a676a2a082a072)) = box30498_7_gram6_run0 := by decide +kernel

private theorem box30498_7_gram6_run : box30498_7_gram5_left.bind (run row30498Orientation.signs 9 0x756265a265a050a2a07270a676a2a082a072) = box30498_7_gram6_run0 :=
  box30498_7_gram6_run0_eq

private def box30498_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram6_run0 0 0 5 10 (40848143362029) false).map Grid.toRows)
private def box30498_7_gram6_left : Option (Grid 12) := box30498_7_gram6_leftRows.map Grid.ofRows
private theorem box30498_7_gram6_left_eq : splitChild? row30498Orientation.signs box30498_7_gram6_run0 0 0 5 10 (40848143362029) false = box30498_7_gram6_left := by decide +kernel

private def box30498_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram6_run0 0 0 5 10 (40848143362029) true).map Grid.toRows)
private def box30498_7_gram6_right : Option (Grid 12) := box30498_7_gram6_rightRows.map Grid.ofRows
private theorem box30498_7_gram6_right_eq : splitChild? row30498Orientation.signs box30498_7_gram6_run0 0 0 5 10 (40848143362029) true = box30498_7_gram6_right := by decide +kernel

private def box30498_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram6_left.bind (run row30498Orientation.signs 12 0x547174a5547174a55471712070a2b762215050a8b7a5b2a5))).map Grid.toRows)
private def box30498_7_gram7_run0 : Option (Grid 12) := box30498_7_gram7_run0Rows.map Grid.ofRows
private theorem box30498_7_gram7_run0_eq : (box30498_7_gram6_left.bind (run row30498Orientation.signs 12 0x547174a5547174a55471712070a2b762215050a8b7a5b2a5)) = box30498_7_gram7_run0 := by decide +kernel

private theorem box30498_7_gram7_run : box30498_7_gram6_left.bind (run row30498Orientation.signs 12 0x547174a5547174a55471712070a2b762215050a8b7a5b2a5) = box30498_7_gram7_run0 :=
  box30498_7_gram7_run0_eq

private def box30498_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram7_run0 0 0 2 10 (-102345187875804) false).map Grid.toRows)
private def box30498_7_gram7_left : Option (Grid 12) := box30498_7_gram7_leftRows.map Grid.ofRows
private theorem box30498_7_gram7_left_eq : splitChild? row30498Orientation.signs box30498_7_gram7_run0 0 0 2 10 (-102345187875804) false = box30498_7_gram7_left := by decide +kernel

private def box30498_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram7_run0 0 0 2 10 (-102345187875804) true).map Grid.toRows)
private def box30498_7_gram7_right : Option (Grid 12) := box30498_7_gram7_rightRows.map Grid.ofRows
private theorem box30498_7_gram7_right_eq : splitChild? row30498Orientation.signs box30498_7_gram7_run0 0 0 2 10 (-102345187875804) true = box30498_7_gram7_right := by decide +kernel

private def box30498_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram7_left.bind (run row30498Orientation.signs 11 0xb794b75475625471b49774a5b475b76576a275a265a2))).map Grid.toRows)
private def box30498_7_gram8_run0 : Option (Grid 12) := box30498_7_gram8_run0Rows.map Grid.ofRows
private theorem box30498_7_gram8_run0_eq : (box30498_7_gram7_left.bind (run row30498Orientation.signs 11 0xb794b75475625471b49774a5b475b76576a275a265a2)) = box30498_7_gram8_run0 := by decide +kernel

private theorem box30498_7_gram8_run : box30498_7_gram7_left.bind (run row30498Orientation.signs 11 0xb794b75475625471b49774a5b475b76576a275a265a2) = box30498_7_gram8_run0 :=
  box30498_7_gram8_run0_eq

def box30498_7_gram8 : Tree 12 := .close 11 0xb794b75475625471b49774a5b475b76576a275a265a2
private theorem box30498_7_gram8_checked : box30498_7_gram8.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram8_run (by decide +kernel)

private def box30498_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram7_right.bind (run row30498Orientation.signs 16 0xb975b7949574b75475625471712095b7b49774a5b475b76576a275a265a270a2))).map Grid.toRows)
private def box30498_7_gram9_run0 : Option (Grid 12) := box30498_7_gram9_run0Rows.map Grid.ofRows
private theorem box30498_7_gram9_run0_eq : (box30498_7_gram7_right.bind (run row30498Orientation.signs 16 0xb975b7949574b75475625471712095b7b49774a5b475b76576a275a265a270a2)) = box30498_7_gram9_run0 := by decide +kernel

private theorem box30498_7_gram9_run : box30498_7_gram7_right.bind (run row30498Orientation.signs 16 0xb975b7949574b75475625471712095b7b49774a5b475b76576a275a265a270a2) = box30498_7_gram9_run0 :=
  box30498_7_gram9_run0_eq

def box30498_7_gram9 : Tree 12 := .close 16 0xb975b7949574b75475625471712095b7b49774a5b475b76576a275a265a270a2
private theorem box30498_7_gram9_checked : box30498_7_gram9.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram9_run (by decide +kernel)

def box30498_7_gram7 : Tree 12 := .split 12 0x547174a5547174a55471712070a2b762215050a8b7a5b2a5 2 10 (-102345187875804) box30498_7_gram8 box30498_7_gram9
private theorem box30498_7_gram7_checked : box30498_7_gram7.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box30498_7_gram7_run box30498_7_gram7_left_eq box30498_7_gram7_right_eq box30498_7_gram8_checked box30498_7_gram9_checked

private def box30498_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram6_right.bind (run row30498Orientation.signs 21 0x42a6647574a5547174a5547154a1a175a120712070a2a082b7627562215050a8b7a5b2a582a565a250a2))).map Grid.toRows)
private def box30498_7_gram10_run0 : Option (Grid 12) := box30498_7_gram10_run0Rows.map Grid.ofRows
private theorem box30498_7_gram10_run0_eq : (box30498_7_gram6_right.bind (run row30498Orientation.signs 21 0x42a6647574a5547174a5547154a1a175a120712070a2a082b7627562215050a8b7a5b2a582a565a250a2)) = box30498_7_gram10_run0 := by decide +kernel

private theorem box30498_7_gram10_run : box30498_7_gram6_right.bind (run row30498Orientation.signs 21 0x42a6647574a5547174a5547154a1a175a120712070a2a082b7627562215050a8b7a5b2a582a565a250a2) = box30498_7_gram10_run0 :=
  box30498_7_gram10_run0_eq

private def box30498_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram10_run0 0 0 2 10 (-102345187875804) false).map Grid.toRows)
private def box30498_7_gram10_left : Option (Grid 12) := box30498_7_gram10_leftRows.map Grid.ofRows
private theorem box30498_7_gram10_left_eq : splitChild? row30498Orientation.signs box30498_7_gram10_run0 0 0 2 10 (-102345187875804) false = box30498_7_gram10_left := by decide +kernel

private def box30498_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram10_run0 0 0 2 10 (-102345187875804) true).map Grid.toRows)
private def box30498_7_gram10_right : Option (Grid 12) := box30498_7_gram10_rightRows.map Grid.ofRows
private theorem box30498_7_gram10_right_eq : splitChild? row30498Orientation.signs box30498_7_gram10_run0 0 0 2 10 (-102345187875804) true = box30498_7_gram10_right := by decide +kernel

private def box30498_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram10_left.bind (run row30498Orientation.signs 19 0xb7a5ba95b795a9759574a954b75475625471a930712095b7b497b76576a265a270a2a382a082))).map Grid.toRows)
private def box30498_7_gram11_run0 : Option (Grid 12) := box30498_7_gram11_run0Rows.map Grid.ofRows
private theorem box30498_7_gram11_run0_eq : (box30498_7_gram10_left.bind (run row30498Orientation.signs 19 0xb7a5ba95b795a9759574a954b75475625471a930712095b7b497b76576a265a270a2a382a082)) = box30498_7_gram11_run0 := by decide +kernel

private theorem box30498_7_gram11_run : box30498_7_gram10_left.bind (run row30498Orientation.signs 19 0xb7a5ba95b795a9759574a954b75475625471a930712095b7b497b76576a265a270a2a382a082) = box30498_7_gram11_run0 :=
  box30498_7_gram11_run0_eq

def box30498_7_gram11 : Tree 12 := .close 19 0xb7a5ba95b795a9759574a954b75475625471a930712095b7b497b76576a265a270a2a382a082
private theorem box30498_7_gram11_checked : box30498_7_gram11.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram11_run (by decide +kernel)

private def box30498_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram10_right.bind (run row30498Orientation.signs 32 0x70424251405154974297219797a692a6957696b574a592a5a975967595749174a95475625471712095b754b7b49774a5a975b475b76576a265a270a250a2a0725471))).map Grid.toRows)
private def box30498_7_gram12_run0 : Option (Grid 12) := box30498_7_gram12_run0Rows.map Grid.ofRows
private theorem box30498_7_gram12_run0_eq : (box30498_7_gram10_right.bind (run row30498Orientation.signs 32 0x70424251405154974297219797a692a6957696b574a592a5a975967595749174a95475625471712095b754b7b49774a5a975b475b76576a265a270a250a2a0725471)) = box30498_7_gram12_run0 := by decide +kernel

private def box30498_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram12_run0.bind (run row30498Orientation.signs 1 0x7042))).map Grid.toRows)
private def box30498_7_gram12_run32 : Option (Grid 12) := box30498_7_gram12_run32Rows.map Grid.ofRows
private theorem box30498_7_gram12_run32_eq : (box30498_7_gram12_run0.bind (run row30498Orientation.signs 1 0x7042)) = box30498_7_gram12_run32 := by decide +kernel

private theorem box30498_7_gram12_run : box30498_7_gram10_right.bind (run row30498Orientation.signs 33 0x70424251405154974297219797a692a6957696b574a592a5a975967595749174a95475625471712095b754b7b49774a5a975b475b76576a265a270a250a2a0725471) = box30498_7_gram12_run32 :=
  run_from_eq row30498Orientation.signs 32 1 0x70424251405154974297219797a692a6957696b574a592a5a975967595749174a95475625471712095b754b7b49774a5a975b475b76576a265a270a250a2a0725471 box30498_7_gram12_run0_eq (box30498_7_gram12_run32_eq)

def box30498_7_gram12 : Tree 12 := .close 33 0x70424251405154974297219797a692a6957696b574a592a5a975967595749174a95475625471712095b754b7b49774a5a975b475b76576a265a270a250a2a0725471
private theorem box30498_7_gram12_checked : box30498_7_gram12.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram12_run (by decide +kernel)

def box30498_7_gram10 : Tree 12 := .split 21 0x42a6647574a5547174a5547154a1a175a120712070a2a082b7627562215050a8b7a5b2a582a565a250a2 2 10 (-102345187875804) box30498_7_gram11 box30498_7_gram12
private theorem box30498_7_gram10_checked : box30498_7_gram10.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram10_run box30498_7_gram10_left_eq box30498_7_gram10_right_eq box30498_7_gram11_checked box30498_7_gram12_checked

def box30498_7_gram6 : Tree 12 := .split 9 0x756265a265a050a2a07270a676a2a082a072 5 10 (40848143362029) box30498_7_gram7 box30498_7_gram10
private theorem box30498_7_gram6_checked : box30498_7_gram6.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box30498_7_gram6_run box30498_7_gram6_left_eq box30498_7_gram6_right_eq box30498_7_gram7_checked box30498_7_gram10_checked

private def box30498_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram5_right.bind (run row30498Orientation.signs 10 0x7562a15265a2a072215065a770a576a250a2a062))).map Grid.toRows)
private def box30498_7_gram13_run0 : Option (Grid 12) := box30498_7_gram13_run0Rows.map Grid.ofRows
private theorem box30498_7_gram13_run0_eq : (box30498_7_gram5_right.bind (run row30498Orientation.signs 10 0x7562a15265a2a072215065a770a576a250a2a062)) = box30498_7_gram13_run0 := by decide +kernel

private theorem box30498_7_gram13_run : box30498_7_gram5_right.bind (run row30498Orientation.signs 10 0x7562a15265a2a072215065a770a576a250a2a062) = box30498_7_gram13_run0 :=
  box30498_7_gram13_run0_eq

private def box30498_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram13_run0 0 0 5 10 (40848143362029) false).map Grid.toRows)
private def box30498_7_gram13_left : Option (Grid 12) := box30498_7_gram13_leftRows.map Grid.ofRows
private theorem box30498_7_gram13_left_eq : splitChild? row30498Orientation.signs box30498_7_gram13_run0 0 0 5 10 (40848143362029) false = box30498_7_gram13_left := by decide +kernel

private def box30498_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram13_run0 0 0 5 10 (40848143362029) true).map Grid.toRows)
private def box30498_7_gram13_right : Option (Grid 12) := box30498_7_gram13_rightRows.map Grid.ofRows
private theorem box30498_7_gram13_right_eq : splitChild? row30498Orientation.signs box30498_7_gram13_run0 0 0 5 10 (40848143362029) true = box30498_7_gram13_right := by decide +kernel

private def box30498_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram13_left.bind (run row30498Orientation.signs 14 0x74a571a5a15461525471712070a2a082876282a521a570a5a15454a1))).map Grid.toRows)
private def box30498_7_gram14_run0 : Option (Grid 12) := box30498_7_gram14_run0Rows.map Grid.ofRows
private theorem box30498_7_gram14_run0_eq : (box30498_7_gram13_left.bind (run row30498Orientation.signs 14 0x74a571a5a15461525471712070a2a082876282a521a570a5a15454a1)) = box30498_7_gram14_run0 := by decide +kernel

private theorem box30498_7_gram14_run : box30498_7_gram13_left.bind (run row30498Orientation.signs 14 0x74a571a5a15461525471712070a2a082876282a521a570a5a15454a1) = box30498_7_gram14_run0 :=
  box30498_7_gram14_run0_eq

private def box30498_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram14_run0 0 0 2 10 (-79145591760654) false).map Grid.toRows)
private def box30498_7_gram14_left : Option (Grid 12) := box30498_7_gram14_leftRows.map Grid.ofRows
private theorem box30498_7_gram14_left_eq : splitChild? row30498Orientation.signs box30498_7_gram14_run0 0 0 2 10 (-79145591760654) false = box30498_7_gram14_left := by decide +kernel

private def box30498_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram14_run0 0 0 2 10 (-79145591760654) true).map Grid.toRows)
private def box30498_7_gram14_right : Option (Grid 12) := box30498_7_gram14_rightRows.map Grid.ofRows
private theorem box30498_7_gram14_right_eq : splitChild? row30498Orientation.signs box30498_7_gram14_run0 0 0 2 10 (-79145591760654) true = box30498_7_gram14_right := by decide +kernel

private def box30498_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram14_left.bind (run row30498Orientation.signs 32 0x92313290916031609230609891b763a732a78697a39732976197b7a692a6908697b596b598a521a5ba95b795a185ba75a9759675b1759175b79495749174a95481738073a3826152547186a032a0712095b787a574a5a975b475b7659574807387a270a2a382a0826072b76275625471b76132a031802150712087a574a582a581a521a5b265807387a276a275a265a270a250a2a382a082a072a1525471))).map Grid.toRows)
private def box30498_7_gram15_run0 : Option (Grid 12) := box30498_7_gram15_run0Rows.map Grid.ofRows
private theorem box30498_7_gram15_run0_eq : (box30498_7_gram14_left.bind (run row30498Orientation.signs 32 0x92313290916031609230609891b763a732a78697a39732976197b7a692a6908697b596b598a521a5ba95b795a185ba75a9759675b1759175b79495749174a95481738073a3826152547186a032a0712095b787a574a5a975b475b7659574807387a270a2a382a0826072b76275625471b76132a031802150712087a574a582a581a521a5b265807387a276a275a265a270a250a2a382a082a072a1525471)) = box30498_7_gram15_run0 := by decide +kernel

private def box30498_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram15_run0.bind (run row30498Orientation.signs 32 0x92313290916031609230609891b763a732a78697a39732976197b7a692a6908697b596b598a521a5ba95b795a185ba75a9759675b1759175b79495749174a95481738073a3826152547186a032a0712095b787a574a5a975b475b7659574))).map Grid.toRows)
private def box30498_7_gram15_run32 : Option (Grid 12) := box30498_7_gram15_run32Rows.map Grid.ofRows
private theorem box30498_7_gram15_run32_eq : (box30498_7_gram15_run0.bind (run row30498Orientation.signs 32 0x92313290916031609230609891b763a732a78697a39732976197b7a692a6908697b596b598a521a5ba95b795a185ba75a9759675b1759175b79495749174a95481738073a3826152547186a032a0712095b787a574a5a975b475b7659574)) = box30498_7_gram15_run32 := by decide +kernel

private def box30498_7_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram15_run32.bind (run row30498Orientation.signs 15 0x92313290916031609230609891b763a732a78697a39732976197b7a692a6))).map Grid.toRows)
private def box30498_7_gram15_run64 : Option (Grid 12) := box30498_7_gram15_run64Rows.map Grid.ofRows
private theorem box30498_7_gram15_run64_eq : (box30498_7_gram15_run32.bind (run row30498Orientation.signs 15 0x92313290916031609230609891b763a732a78697a39732976197b7a692a6)) = box30498_7_gram15_run64 := by decide +kernel

private theorem box30498_7_gram15_run : box30498_7_gram14_left.bind (run row30498Orientation.signs 79 0x92313290916031609230609891b763a732a78697a39732976197b7a692a6908697b596b598a521a5ba95b795a185ba75a9759675b1759175b79495749174a95481738073a3826152547186a032a0712095b787a574a5a975b475b7659574807387a270a2a382a0826072b76275625471b76132a031802150712087a574a582a581a521a5b265807387a276a275a265a270a250a2a382a082a072a1525471) = box30498_7_gram15_run64 :=
  run_from_eq row30498Orientation.signs 32 47 0x92313290916031609230609891b763a732a78697a39732976197b7a692a6908697b596b598a521a5ba95b795a185ba75a9759675b1759175b79495749174a95481738073a3826152547186a032a0712095b787a574a5a975b475b7659574807387a270a2a382a0826072b76275625471b76132a031802150712087a574a582a581a521a5b265807387a276a275a265a270a250a2a382a082a072a1525471 box30498_7_gram15_run0_eq (run_from_eq row30498Orientation.signs 32 15 0x92313290916031609230609891b763a732a78697a39732976197b7a692a6908697b596b598a521a5ba95b795a185ba75a9759675b1759175b79495749174a95481738073a3826152547186a032a0712095b787a574a5a975b475b7659574 box30498_7_gram15_run32_eq (box30498_7_gram15_run64_eq))

def box30498_7_gram15 : Tree 12 := .close 79 0x92313290916031609230609891b763a732a78697a39732976197b7a692a6908697b596b598a521a5ba95b795a185ba75a9759675b1759175b79495749174a95481738073a3826152547186a032a0712095b787a574a5a975b475b7659574807387a270a2a382a0826072b76275625471b76132a031802150712087a574a582a581a521a5b265807387a276a275a265a270a250a2a382a082a072a1525471
private theorem box30498_7_gram15_checked : box30498_7_gram15.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram15_run (by decide +kernel)

private def box30498_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram14_right.bind (run row30498Orientation.signs 32 0xa54154b7b497b7a674a5ba75b475b7945471b761712074a5b475b17561525471b7612150712074a521a5a185817370a250a2a082b7627562ba52615254713180712087a574a582a581a521a5b265a154807387a276a275a265a270a2a1525471))).map Grid.toRows)
private def box30498_7_gram16_run0 : Option (Grid 12) := box30498_7_gram16_run0Rows.map Grid.ofRows
private theorem box30498_7_gram16_run0_eq : (box30498_7_gram14_right.bind (run row30498Orientation.signs 32 0xa54154b7b497b7a674a5ba75b475b7945471b761712074a5b475b17561525471b7612150712074a521a5a185817370a250a2a082b7627562ba52615254713180712087a574a582a581a521a5b265a154807387a276a275a265a270a2a1525471)) = box30498_7_gram16_run0 := by decide +kernel

private def box30498_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram16_run0.bind (run row30498Orientation.signs 16 0xa54154b7b497b7a674a5ba75b475b7945471b761712074a5b475b17561525471))).map Grid.toRows)
private def box30498_7_gram16_run32 : Option (Grid 12) := box30498_7_gram16_run32Rows.map Grid.ofRows
private theorem box30498_7_gram16_run32_eq : (box30498_7_gram16_run0.bind (run row30498Orientation.signs 16 0xa54154b7b497b7a674a5ba75b475b7945471b761712074a5b475b17561525471)) = box30498_7_gram16_run32 := by decide +kernel

private theorem box30498_7_gram16_run : box30498_7_gram14_right.bind (run row30498Orientation.signs 48 0xa54154b7b497b7a674a5ba75b475b7945471b761712074a5b475b17561525471b7612150712074a521a5a185817370a250a2a082b7627562ba52615254713180712087a574a582a581a521a5b265a154807387a276a275a265a270a2a1525471) = box30498_7_gram16_run32 :=
  run_from_eq row30498Orientation.signs 32 16 0xa54154b7b497b7a674a5ba75b475b7945471b761712074a5b475b17561525471b7612150712074a521a5a185817370a250a2a082b7627562ba52615254713180712087a574a582a581a521a5b265a154807387a276a275a265a270a2a1525471 box30498_7_gram16_run0_eq (box30498_7_gram16_run32_eq)

def box30498_7_gram16 : Tree 12 := .close 48 0xa54154b7b497b7a674a5ba75b475b7945471b761712074a5b475b17561525471b7612150712074a521a5a185817370a250a2a082b7627562ba52615254713180712087a574a582a581a521a5b265a154807387a276a275a265a270a2a1525471
private theorem box30498_7_gram16_checked : box30498_7_gram16.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram16_run (by decide +kernel)

def box30498_7_gram14 : Tree 12 := .split 14 0x74a571a5a15461525471712070a2a082876282a521a570a5a15454a1 2 10 (-79145591760654) box30498_7_gram15 box30498_7_gram16
private theorem box30498_7_gram14_checked : box30498_7_gram14.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box30498_7_gram14_run box30498_7_gram14_left_eq box30498_7_gram14_right_eq box30498_7_gram15_checked box30498_7_gram16_checked

private def box30498_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram13_right.bind (run row30498Orientation.signs 12 0x74a5a1545471712070a254a1215070a5756265a250a2a152))).map Grid.toRows)
private def box30498_7_gram17_run0 : Option (Grid 12) := box30498_7_gram17_run0Rows.map Grid.ofRows
private theorem box30498_7_gram17_run0_eq : (box30498_7_gram13_right.bind (run row30498Orientation.signs 12 0x74a5a1545471712070a254a1215070a5756265a250a2a152)) = box30498_7_gram17_run0 := by decide +kernel

private theorem box30498_7_gram17_run : box30498_7_gram13_right.bind (run row30498Orientation.signs 12 0x74a5a1545471712070a254a1215070a5756265a250a2a152) = box30498_7_gram17_run0 :=
  box30498_7_gram17_run0_eq

private def box30498_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram17_run0 0 0 2 10 (-79145591760654) false).map Grid.toRows)
private def box30498_7_gram17_left : Option (Grid 12) := box30498_7_gram17_leftRows.map Grid.ofRows
private theorem box30498_7_gram17_left_eq : splitChild? row30498Orientation.signs box30498_7_gram17_run0 0 0 2 10 (-79145591760654) false = box30498_7_gram17_left := by decide +kernel

private def box30498_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram17_run0 0 0 2 10 (-79145591760654) true).map Grid.toRows)
private def box30498_7_gram17_right : Option (Grid 12) := box30498_7_gram17_rightRows.map Grid.ofRows
private theorem box30498_7_gram17_right_eq : splitChild? row30498Orientation.signs box30498_7_gram17_run0 0 0 2 10 (-79145591760654) true = box30498_7_gram17_right := by decide +kernel

private def box30498_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram17_left.bind (run row30498Orientation.signs 32 0xb2a6b27676b5b2a5ba95b795a975b7949574a9545471712095b774a521a5a975b475b765a15470a2a082b76275625471712074a5b2a582a521a5b26576a275a265a270a2a0825471))).map Grid.toRows)
private def box30498_7_gram18_run0 : Option (Grid 12) := box30498_7_gram18_run0Rows.map Grid.ofRows
private theorem box30498_7_gram18_run0_eq : (box30498_7_gram17_left.bind (run row30498Orientation.signs 32 0xb2a6b27676b5b2a5ba95b795a975b7949574a9545471712095b774a521a5a975b475b765a15470a2a082b76275625471712074a5b2a582a521a5b26576a275a265a270a2a0825471)) = box30498_7_gram18_run0 := by decide +kernel

private def box30498_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram18_run0.bind (run row30498Orientation.signs 4 0xb2a6b27676b5b2a5))).map Grid.toRows)
private def box30498_7_gram18_run32 : Option (Grid 12) := box30498_7_gram18_run32Rows.map Grid.ofRows
private theorem box30498_7_gram18_run32_eq : (box30498_7_gram18_run0.bind (run row30498Orientation.signs 4 0xb2a6b27676b5b2a5)) = box30498_7_gram18_run32 := by decide +kernel

private theorem box30498_7_gram18_run : box30498_7_gram17_left.bind (run row30498Orientation.signs 36 0xb2a6b27676b5b2a5ba95b795a975b7949574a9545471712095b774a521a5a975b475b765a15470a2a082b76275625471712074a5b2a582a521a5b26576a275a265a270a2a0825471) = box30498_7_gram18_run32 :=
  run_from_eq row30498Orientation.signs 32 4 0xb2a6b27676b5b2a5ba95b795a975b7949574a9545471712095b774a521a5a975b475b765a15470a2a082b76275625471712074a5b2a582a521a5b26576a275a265a270a2a0825471 box30498_7_gram18_run0_eq (box30498_7_gram18_run32_eq)

def box30498_7_gram18 : Tree 12 := .close 36 0xb2a6b27676b5b2a5ba95b795a975b7949574a9545471712095b774a521a5a975b475b765a15470a2a082b76275625471712074a5b2a582a521a5b26576a275a265a270a2a0825471
private theorem box30498_7_gram18_checked : box30498_7_gram18.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram18_run (by decide +kernel)

private def box30498_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram17_right.bind (run row30498Orientation.signs 32 0x719696b571a596a491a461a49574a154645261525471425171b995b754b7b49774a542a521a5a975b475b17591a4b794a1947194b76254717120421095b7549774a521a540a5a975b475b2759175b794a154547195b754b7b49774a5b475b7945471712074a521a5b475a1545471b761712074a521a5b765a15470a2a082b7627562a15261525471712074a582a521a5b26576a275a265a270a2))).map Grid.toRows)
private def box30498_7_gram19_run0 : Option (Grid 12) := box30498_7_gram19_run0Rows.map Grid.ofRows
private theorem box30498_7_gram19_run0_eq : (box30498_7_gram17_right.bind (run row30498Orientation.signs 32 0x719696b571a596a491a461a49574a154645261525471425171b995b754b7b49774a542a521a5a975b475b17591a4b794a1947194b76254717120421095b7549774a521a540a5a975b475b2759175b794a154547195b754b7b49774a5b475b7945471712074a521a5b475a1545471b761712074a521a5b765a15470a2a082b7627562a15261525471712074a582a521a5b26576a275a265a270a2)) = box30498_7_gram19_run0 := by decide +kernel

private def box30498_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram19_run0.bind (run row30498Orientation.signs 32 0x719696b571a596a491a461a49574a154645261525471425171b995b754b7b49774a542a521a5a975b475b17591a4b794a1947194b76254717120421095b7549774a521a540a5a975b475b2759175b794a154547195b754b7b497))).map Grid.toRows)
private def box30498_7_gram19_run32 : Option (Grid 12) := box30498_7_gram19_run32Rows.map Grid.ofRows
private theorem box30498_7_gram19_run32_eq : (box30498_7_gram19_run0.bind (run row30498Orientation.signs 32 0x719696b571a596a491a461a49574a154645261525471425171b995b754b7b49774a542a521a5a975b475b17591a4b794a1947194b76254717120421095b7549774a521a540a5a975b475b2759175b794a154547195b754b7b497)) = box30498_7_gram19_run32 := by decide +kernel

private def box30498_7_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram19_run32.bind (run row30498Orientation.signs 13 0x719696b571a596a491a461a49574a154645261525471425171b9))).map Grid.toRows)
private def box30498_7_gram19_run64 : Option (Grid 12) := box30498_7_gram19_run64Rows.map Grid.ofRows
private theorem box30498_7_gram19_run64_eq : (box30498_7_gram19_run32.bind (run row30498Orientation.signs 13 0x719696b571a596a491a461a49574a154645261525471425171b9)) = box30498_7_gram19_run64 := by decide +kernel

private theorem box30498_7_gram19_run : box30498_7_gram17_right.bind (run row30498Orientation.signs 77 0x719696b571a596a491a461a49574a154645261525471425171b995b754b7b49774a542a521a5a975b475b17591a4b794a1947194b76254717120421095b7549774a521a540a5a975b475b2759175b794a154547195b754b7b49774a5b475b7945471712074a521a5b475a1545471b761712074a521a5b765a15470a2a082b7627562a15261525471712074a582a521a5b26576a275a265a270a2) = box30498_7_gram19_run64 :=
  run_from_eq row30498Orientation.signs 32 45 0x719696b571a596a491a461a49574a154645261525471425171b995b754b7b49774a542a521a5a975b475b17591a4b794a1947194b76254717120421095b7549774a521a540a5a975b475b2759175b794a154547195b754b7b49774a5b475b7945471712074a521a5b475a1545471b761712074a521a5b765a15470a2a082b7627562a15261525471712074a582a521a5b26576a275a265a270a2 box30498_7_gram19_run0_eq (run_from_eq row30498Orientation.signs 32 13 0x719696b571a596a491a461a49574a154645261525471425171b995b754b7b49774a542a521a5a975b475b17591a4b794a1947194b76254717120421095b7549774a521a540a5a975b475b2759175b794a154547195b754b7b497 box30498_7_gram19_run32_eq (box30498_7_gram19_run64_eq))

def box30498_7_gram19 : Tree 12 := .close 77 0x719696b571a596a491a461a49574a154645261525471425171b995b754b7b49774a542a521a5a975b475b17591a4b794a1947194b76254717120421095b7549774a521a540a5a975b475b2759175b794a154547195b754b7b49774a5b475b7945471712074a521a5b475a1545471b761712074a521a5b765a15470a2a082b7627562a15261525471712074a582a521a5b26576a275a265a270a2
private theorem box30498_7_gram19_checked : box30498_7_gram19.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram19_run (by decide +kernel)

def box30498_7_gram17 : Tree 12 := .split 12 0x74a5a1545471712070a254a1215070a5756265a250a2a152 2 10 (-79145591760654) box30498_7_gram18 box30498_7_gram19
private theorem box30498_7_gram17_checked : box30498_7_gram17.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram17_run box30498_7_gram17_left_eq box30498_7_gram17_right_eq box30498_7_gram18_checked box30498_7_gram19_checked

def box30498_7_gram13 : Tree 12 := .split 10 0x7562a15265a2a072215065a770a576a250a2a062 5 10 (40848143362029) box30498_7_gram14 box30498_7_gram17
private theorem box30498_7_gram13_checked : box30498_7_gram13.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram13_run box30498_7_gram13_left_eq box30498_7_gram13_right_eq box30498_7_gram14_checked box30498_7_gram17_checked

def box30498_7_gram5 : Tree 12 := .split 1 0xa154 2 10 (-90745389818229) box30498_7_gram6 box30498_7_gram13
theorem box30498_7_gram5_checked : box30498_7_gram5.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box30498_7_gram5_run box30498_7_gram5_left_eq box30498_7_gram5_right_eq box30498_7_gram6_checked box30498_7_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
