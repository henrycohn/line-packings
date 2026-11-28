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
private theorem box30498_7_gram20_run : box30498_7_gram4_right.bind (run row30498Orientation.signs 0 0x0) = box30498_7_gram4_right :=
  run_from_zero row30498Orientation.signs 0 box30498_7_gram4_right

private def box30498_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram4_right 0 0 2 10 (-90745389818229) false).map Grid.toRows)
private def box30498_7_gram20_left : Option (Grid 12) := box30498_7_gram20_leftRows.map Grid.ofRows
private theorem box30498_7_gram20_left_eq : splitChild? row30498Orientation.signs box30498_7_gram4_right 0 0 2 10 (-90745389818229) false = box30498_7_gram20_left := by decide +kernel

private def box30498_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram4_right 0 0 2 10 (-90745389818229) true).map Grid.toRows)
private def box30498_7_gram20_right : Option (Grid 12) := box30498_7_gram20_rightRows.map Grid.ofRows
private theorem box30498_7_gram20_right_eq : splitChild? row30498Orientation.signs box30498_7_gram4_right 0 0 2 10 (-90745389818229) true = box30498_7_gram20_right := by decide +kernel

private def box30498_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram20_left.bind (run row30498Orientation.signs 6 0x50a2a07270a676a2a082a072))).map Grid.toRows)
private def box30498_7_gram21_run0 : Option (Grid 12) := box30498_7_gram21_run0Rows.map Grid.ofRows
private theorem box30498_7_gram21_run0_eq : (box30498_7_gram20_left.bind (run row30498Orientation.signs 6 0x50a2a07270a676a2a082a072)) = box30498_7_gram21_run0 := by decide +kernel

private theorem box30498_7_gram21_run : box30498_7_gram20_left.bind (run row30498Orientation.signs 6 0x50a2a07270a676a2a082a072) = box30498_7_gram21_run0 :=
  box30498_7_gram21_run0_eq

private def box30498_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram21_run0 0 0 5 10 (80251227140529) false).map Grid.toRows)
private def box30498_7_gram21_left : Option (Grid 12) := box30498_7_gram21_leftRows.map Grid.ofRows
private theorem box30498_7_gram21_left_eq : splitChild? row30498Orientation.signs box30498_7_gram21_run0 0 0 5 10 (80251227140529) false = box30498_7_gram21_left := by decide +kernel

private def box30498_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram21_run0 0 0 5 10 (80251227140529) true).map Grid.toRows)
private def box30498_7_gram21_right : Option (Grid 12) := box30498_7_gram21_rightRows.map Grid.ofRows
private theorem box30498_7_gram21_right_eq : splitChild? row30498Orientation.signs box30498_7_gram21_run0 0 0 5 10 (80251227140529) true = box30498_7_gram21_right := by decide +kernel

private def box30498_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram21_left.bind (run row30498Orientation.signs 4 0x65a050a8b7a5b2a5))).map Grid.toRows)
private def box30498_7_gram22_run0 : Option (Grid 12) := box30498_7_gram22_run0Rows.map Grid.ofRows
private theorem box30498_7_gram22_run0_eq : (box30498_7_gram21_left.bind (run row30498Orientation.signs 4 0x65a050a8b7a5b2a5)) = box30498_7_gram22_run0 := by decide +kernel

private theorem box30498_7_gram22_run : box30498_7_gram21_left.bind (run row30498Orientation.signs 4 0x65a050a8b7a5b2a5) = box30498_7_gram22_run0 :=
  box30498_7_gram22_run0_eq

private def box30498_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram22_run0 0 0 2 10 (-102345187875804) false).map Grid.toRows)
private def box30498_7_gram22_left : Option (Grid 12) := box30498_7_gram22_leftRows.map Grid.ofRows
private theorem box30498_7_gram22_left_eq : splitChild? row30498Orientation.signs box30498_7_gram22_run0 0 0 2 10 (-102345187875804) false = box30498_7_gram22_left := by decide +kernel

private def box30498_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram22_run0 0 0 2 10 (-102345187875804) true).map Grid.toRows)
private def box30498_7_gram22_right : Option (Grid 12) := box30498_7_gram22_rightRows.map Grid.ofRows
private theorem box30498_7_gram22_right_eq : splitChild? row30498Orientation.signs box30498_7_gram22_run0 0 0 2 10 (-102345187875804) true = box30498_7_gram22_right := by decide +kernel

private def box30498_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram22_left.bind (run row30498Orientation.signs 32 0x5410549740a674a5647550a4a0546082547140515041712095b7549771b475627032712040ba95b732a7b49765a270a2a3826072ba62b762b05265a082a032a0215050a8b2a6b2a5b0a576a275a250a2a382a082a072))).map Grid.toRows)
private def box30498_7_gram23_run0 : Option (Grid 12) := box30498_7_gram23_run0Rows.map Grid.ofRows
private theorem box30498_7_gram23_run0_eq : (box30498_7_gram22_left.bind (run row30498Orientation.signs 32 0x5410549740a674a5647550a4a0546082547140515041712095b7549771b475627032712040ba95b732a7b49765a270a2a3826072ba62b762b05265a082a032a0215050a8b2a6b2a5b0a576a275a250a2a382a082a072)) = box30498_7_gram23_run0 := by decide +kernel

private def box30498_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram23_run0.bind (run row30498Orientation.signs 11 0x5410549740a674a5647550a4a0546082547140515041))).map Grid.toRows)
private def box30498_7_gram23_run32 : Option (Grid 12) := box30498_7_gram23_run32Rows.map Grid.ofRows
private theorem box30498_7_gram23_run32_eq : (box30498_7_gram23_run0.bind (run row30498Orientation.signs 11 0x5410549740a674a5647550a4a0546082547140515041)) = box30498_7_gram23_run32 := by decide +kernel

private theorem box30498_7_gram23_run : box30498_7_gram22_left.bind (run row30498Orientation.signs 43 0x5410549740a674a5647550a4a0546082547140515041712095b7549771b475627032712040ba95b732a7b49765a270a2a3826072ba62b762b05265a082a032a0215050a8b2a6b2a5b0a576a275a250a2a382a082a072) = box30498_7_gram23_run32 :=
  run_from_eq row30498Orientation.signs 32 11 0x5410549740a674a5647550a4a0546082547140515041712095b7549771b475627032712040ba95b732a7b49765a270a2a3826072ba62b762b05265a082a032a0215050a8b2a6b2a5b0a576a275a250a2a382a082a072 box30498_7_gram23_run0_eq (box30498_7_gram23_run32_eq)

def box30498_7_gram23 : Tree 12 := .close 43 0x5410549740a674a5647550a4a0546082547140515041712095b7549771b475627032712040ba95b732a7b49765a270a2a3826072ba62b762b05265a082a032a0215050a8b2a6b2a5b0a576a275a250a2a382a082a072
private theorem box30498_7_gram23_checked : box30498_7_gram23.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram23_run (by decide +kernel)

private def box30498_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram22_right.bind (run row30498Orientation.signs 32 0xa0545471405150417120549774a571a540a52175a19450a15471712071a5a17591752175a19471945497a9759175712095b7b76275622150b26576a265a270a250a2a072))).map Grid.toRows)
private def box30498_7_gram24_run0 : Option (Grid 12) := box30498_7_gram24_run0Rows.map Grid.ofRows
private theorem box30498_7_gram24_run0_eq : (box30498_7_gram22_right.bind (run row30498Orientation.signs 32 0xa0545471405150417120549774a571a540a52175a19450a15471712071a5a17591752175a19471945497a9759175712095b7b76275622150b26576a265a270a250a2a072)) = box30498_7_gram24_run0 := by decide +kernel

private def box30498_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram24_run0.bind (run row30498Orientation.signs 2 0xa0545471))).map Grid.toRows)
private def box30498_7_gram24_run32 : Option (Grid 12) := box30498_7_gram24_run32Rows.map Grid.ofRows
private theorem box30498_7_gram24_run32_eq : (box30498_7_gram24_run0.bind (run row30498Orientation.signs 2 0xa0545471)) = box30498_7_gram24_run32 := by decide +kernel

private theorem box30498_7_gram24_run : box30498_7_gram22_right.bind (run row30498Orientation.signs 34 0xa0545471405150417120549774a571a540a52175a19450a15471712071a5a17591752175a19471945497a9759175712095b7b76275622150b26576a265a270a250a2a072) = box30498_7_gram24_run32 :=
  run_from_eq row30498Orientation.signs 32 2 0xa0545471405150417120549774a571a540a52175a19450a15471712071a5a17591752175a19471945497a9759175712095b7b76275622150b26576a265a270a250a2a072 box30498_7_gram24_run0_eq (box30498_7_gram24_run32_eq)

def box30498_7_gram24 : Tree 12 := .close 34 0xa0545471405150417120549774a571a540a52175a19450a15471712071a5a17591752175a19471945497a9759175712095b7b76275622150b26576a265a270a250a2a072
private theorem box30498_7_gram24_checked : box30498_7_gram24.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram24_run (by decide +kernel)

def box30498_7_gram22 : Tree 12 := .split 4 0x65a050a8b7a5b2a5 2 10 (-102345187875804) box30498_7_gram23 box30498_7_gram24
private theorem box30498_7_gram22_checked : box30498_7_gram22.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box30498_7_gram22_run box30498_7_gram22_left_eq box30498_7_gram22_right_eq box30498_7_gram23_checked box30498_7_gram24_checked

private def box30498_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram21_right.bind (run row30498Orientation.signs 2 0xb7a5b2a5))).map Grid.toRows)
private def box30498_7_gram25_run0 : Option (Grid 12) := box30498_7_gram25_run0Rows.map Grid.ofRows
private theorem box30498_7_gram25_run0_eq : (box30498_7_gram21_right.bind (run row30498Orientation.signs 2 0xb7a5b2a5)) = box30498_7_gram25_run0 := by decide +kernel

private theorem box30498_7_gram25_run : box30498_7_gram21_right.bind (run row30498Orientation.signs 2 0xb7a5b2a5) = box30498_7_gram25_run0 :=
  box30498_7_gram25_run0_eq

private def box30498_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram25_run0 0 0 2 10 (-102345187875804) false).map Grid.toRows)
private def box30498_7_gram25_left : Option (Grid 12) := box30498_7_gram25_leftRows.map Grid.ofRows
private theorem box30498_7_gram25_left_eq : splitChild? row30498Orientation.signs box30498_7_gram25_run0 0 0 2 10 (-102345187875804) false = box30498_7_gram25_left := by decide +kernel

private def box30498_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram25_run0 0 0 2 10 (-102345187875804) true).map Grid.toRows)
private def box30498_7_gram25_right : Option (Grid 12) := box30498_7_gram25_rightRows.map Grid.ofRows
private theorem box30498_7_gram25_right_eq : splitChild? row30498Orientation.signs box30498_7_gram25_run0 0 0 2 10 (-102345187875804) true = box30498_7_gram25_right := by decide +kernel

private def box30498_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram25_left.bind (run row30498Orientation.signs 26 0x60a46472a0526052425140515041541040ba54b7b49742a6a0826072ba62b762b0524051215050a8b2a6b2a576a265a250a2a072))).map Grid.toRows)
private def box30498_7_gram26_run0 : Option (Grid 12) := box30498_7_gram26_run0Rows.map Grid.ofRows
private theorem box30498_7_gram26_run0_eq : (box30498_7_gram25_left.bind (run row30498Orientation.signs 26 0x60a46472a0526052425140515041541040ba54b7b49742a6a0826072ba62b762b0524051215050a8b2a6b2a576a265a250a2a072)) = box30498_7_gram26_run0 := by decide +kernel

private theorem box30498_7_gram26_run : box30498_7_gram25_left.bind (run row30498Orientation.signs 26 0x60a46472a0526052425140515041541040ba54b7b49742a6a0826072ba62b762b0524051215050a8b2a6b2a576a265a250a2a072) = box30498_7_gram26_run0 :=
  box30498_7_gram26_run0_eq

def box30498_7_gram26 : Tree 12 := .close 26 0x60a46472a0526052425140515041541040ba54b7b49742a6a0826072ba62b762b0524051215050a8b2a6b2a576a265a250a2a072
private theorem box30498_7_gram26_checked : box30498_7_gram26.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram26_run (by decide +kernel)

private def box30498_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram25_right.bind (run row30498Orientation.signs 11 0x95b7b4976072b7628762b05250a876a250a2a072ba62))).map Grid.toRows)
private def box30498_7_gram27_run0 : Option (Grid 12) := box30498_7_gram27_run0Rows.map Grid.ofRows
private theorem box30498_7_gram27_run0_eq : (box30498_7_gram25_right.bind (run row30498Orientation.signs 11 0x95b7b4976072b7628762b05250a876a250a2a072ba62)) = box30498_7_gram27_run0 := by decide +kernel

private theorem box30498_7_gram27_run : box30498_7_gram25_right.bind (run row30498Orientation.signs 11 0x95b7b4976072b7628762b05250a876a250a2a072ba62) = box30498_7_gram27_run0 :=
  box30498_7_gram27_run0_eq

private def box30498_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram27_run0 0 0 5 10 (90101998085154) false).map Grid.toRows)
private def box30498_7_gram27_left : Option (Grid 12) := box30498_7_gram27_leftRows.map Grid.ofRows
private theorem box30498_7_gram27_left_eq : splitChild? row30498Orientation.signs box30498_7_gram27_run0 0 0 5 10 (90101998085154) false = box30498_7_gram27_left := by decide +kernel

private def box30498_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram27_run0 0 0 5 10 (90101998085154) true).map Grid.toRows)
private def box30498_7_gram27_right : Option (Grid 12) := box30498_7_gram27_rightRows.map Grid.ofRows
private theorem box30498_7_gram27_right_eq : splitChild? row30498Orientation.signs box30498_7_gram27_run0 0 0 5 10 (90101998085154) true = box30498_7_gram27_right := by decide +kernel

private def box30498_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram27_left.bind (run row30498Orientation.signs 32 0x50a440a2a0424051504154a042a04280549742a640a684a5647580735471405150417120541040ba95b7549770a2a0826082b7627562b0524051215050a895b75497b7a587a5b2a582a575a265a265a0))).map Grid.toRows)
private def box30498_7_gram28_run0 : Option (Grid 12) := box30498_7_gram28_run0Rows.map Grid.ofRows
private theorem box30498_7_gram28_run0_eq : (box30498_7_gram27_left.bind (run row30498Orientation.signs 32 0x50a440a2a0424051504154a042a04280549742a640a684a5647580735471405150417120541040ba95b7549770a2a0826082b7627562b0524051215050a895b75497b7a587a5b2a582a575a265a265a0)) = box30498_7_gram28_run0 := by decide +kernel

private def box30498_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram28_run0.bind (run row30498Orientation.signs 8 0x50a440a2a0424051504154a042a04280))).map Grid.toRows)
private def box30498_7_gram28_run32 : Option (Grid 12) := box30498_7_gram28_run32Rows.map Grid.ofRows
private theorem box30498_7_gram28_run32_eq : (box30498_7_gram28_run0.bind (run row30498Orientation.signs 8 0x50a440a2a0424051504154a042a04280)) = box30498_7_gram28_run32 := by decide +kernel

private theorem box30498_7_gram28_run : box30498_7_gram27_left.bind (run row30498Orientation.signs 40 0x50a440a2a0424051504154a042a04280549742a640a684a5647580735471405150417120541040ba95b7549770a2a0826082b7627562b0524051215050a895b75497b7a587a5b2a582a575a265a265a0) = box30498_7_gram28_run32 :=
  run_from_eq row30498Orientation.signs 32 8 0x50a440a2a0424051504154a042a04280549742a640a684a5647580735471405150417120541040ba95b7549770a2a0826082b7627562b0524051215050a895b75497b7a587a5b2a582a575a265a265a0 box30498_7_gram28_run0_eq (box30498_7_gram28_run32_eq)

def box30498_7_gram28 : Tree 12 := .close 40 0x50a440a2a0424051504154a042a04280549742a640a684a5647580735471405150417120541040ba95b7549770a2a0826082b7627562b0524051215050a895b75497b7a587a5b2a582a575a265a265a0
private theorem box30498_7_gram28_checked : box30498_7_gram28.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram28_run (by decide +kernel)

private def box30498_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram27_right.bind (run row30498Orientation.signs 32 0xb1757165b1a461a4b794a1547542a1b071b065a0b4a064a042a0ba60541040a642a5b0a454a270a2b052a0526052405150416480541054ba549742a640a6b4a584a564758073ba60541040ba95b754b7b4976082b762b0524051ba6054b7b7a587a5b2a5b0a565a250a2))).map Grid.toRows)
private def box30498_7_gram29_run0 : Option (Grid 12) := box30498_7_gram29_run0Rows.map Grid.ofRows
private theorem box30498_7_gram29_run0_eq : (box30498_7_gram27_right.bind (run row30498Orientation.signs 32 0xb1757165b1a461a4b794a1547542a1b071b065a0b4a064a042a0ba60541040a642a5b0a454a270a2b052a0526052405150416480541054ba549742a640a6b4a584a564758073ba60541040ba95b754b7b4976082b762b0524051ba6054b7b7a587a5b2a5b0a565a250a2)) = box30498_7_gram29_run0 := by decide +kernel

private def box30498_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram29_run0.bind (run row30498Orientation.signs 21 0xb1757165b1a461a4b794a1547542a1b071b065a0b4a064a042a0ba60541040a642a5b0a454a270a2b052))).map Grid.toRows)
private def box30498_7_gram29_run32 : Option (Grid 12) := box30498_7_gram29_run32Rows.map Grid.ofRows
private theorem box30498_7_gram29_run32_eq : (box30498_7_gram29_run0.bind (run row30498Orientation.signs 21 0xb1757165b1a461a4b794a1547542a1b071b065a0b4a064a042a0ba60541040a642a5b0a454a270a2b052)) = box30498_7_gram29_run32 := by decide +kernel

private theorem box30498_7_gram29_run : box30498_7_gram27_right.bind (run row30498Orientation.signs 53 0xb1757165b1a461a4b794a1547542a1b071b065a0b4a064a042a0ba60541040a642a5b0a454a270a2b052a0526052405150416480541054ba549742a640a6b4a584a564758073ba60541040ba95b754b7b4976082b762b0524051ba6054b7b7a587a5b2a5b0a565a250a2) = box30498_7_gram29_run32 :=
  run_from_eq row30498Orientation.signs 32 21 0xb1757165b1a461a4b794a1547542a1b071b065a0b4a064a042a0ba60541040a642a5b0a454a270a2b052a0526052405150416480541054ba549742a640a6b4a584a564758073ba60541040ba95b754b7b4976082b762b0524051ba6054b7b7a587a5b2a5b0a565a250a2 box30498_7_gram29_run0_eq (box30498_7_gram29_run32_eq)

def box30498_7_gram29 : Tree 12 := .close 53 0xb1757165b1a461a4b794a1547542a1b071b065a0b4a064a042a0ba60541040a642a5b0a454a270a2b052a0526052405150416480541054ba549742a640a6b4a584a564758073ba60541040ba95b754b7b4976082b762b0524051ba6054b7b7a587a5b2a5b0a565a250a2
private theorem box30498_7_gram29_checked : box30498_7_gram29.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram29_run (by decide +kernel)

def box30498_7_gram27 : Tree 12 := .split 11 0x95b7b4976072b7628762b05250a876a250a2a072ba62 5 10 (90101998085154) box30498_7_gram28 box30498_7_gram29
private theorem box30498_7_gram27_checked : box30498_7_gram27.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram27_run box30498_7_gram27_left_eq box30498_7_gram27_right_eq box30498_7_gram28_checked box30498_7_gram29_checked

def box30498_7_gram25 : Tree 12 := .split 2 0xb7a5b2a5 2 10 (-102345187875804) box30498_7_gram26 box30498_7_gram27
private theorem box30498_7_gram25_checked : box30498_7_gram25.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram25_run box30498_7_gram25_left_eq box30498_7_gram25_right_eq box30498_7_gram26_checked box30498_7_gram27_checked

def box30498_7_gram21 : Tree 12 := .split 6 0x50a2a07270a676a2a082a072 5 10 (80251227140529) box30498_7_gram22 box30498_7_gram25
private theorem box30498_7_gram21_checked : box30498_7_gram21.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box30498_7_gram21_run box30498_7_gram21_left_eq box30498_7_gram21_right_eq box30498_7_gram22_checked box30498_7_gram25_checked

private def box30498_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram20_right.bind (run row30498Orientation.signs 3 0x876276a2a072))).map Grid.toRows)
private def box30498_7_gram30_run0 : Option (Grid 12) := box30498_7_gram30_run0Rows.map Grid.ofRows
private theorem box30498_7_gram30_run0_eq : (box30498_7_gram20_right.bind (run row30498Orientation.signs 3 0x876276a2a072)) = box30498_7_gram30_run0 := by decide +kernel

private theorem box30498_7_gram30_run : box30498_7_gram20_right.bind (run row30498Orientation.signs 3 0x876276a2a072) = box30498_7_gram30_run0 :=
  box30498_7_gram30_run0_eq

private def box30498_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram30_run0 0 0 5 10 (80251227140529) false).map Grid.toRows)
private def box30498_7_gram30_left : Option (Grid 12) := box30498_7_gram30_leftRows.map Grid.ofRows
private theorem box30498_7_gram30_left_eq : splitChild? row30498Orientation.signs box30498_7_gram30_run0 0 0 5 10 (80251227140529) false = box30498_7_gram30_left := by decide +kernel

private def box30498_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram30_run0 0 0 5 10 (80251227140529) true).map Grid.toRows)
private def box30498_7_gram30_right : Option (Grid 12) := box30498_7_gram30_rightRows.map Grid.ofRows
private theorem box30498_7_gram30_right_eq : splitChild? row30498Orientation.signs box30498_7_gram30_run0 0 0 5 10 (80251227140529) true = box30498_7_gram30_right := by decide +kernel

private def box30498_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram30_left.bind (run row30498Orientation.signs 7 0x70a66082b76265a7b7a5b2a575a2))).map Grid.toRows)
private def box30498_7_gram31_run0 : Option (Grid 12) := box30498_7_gram31_run0Rows.map Grid.ofRows
private theorem box30498_7_gram31_run0_eq : (box30498_7_gram30_left.bind (run row30498Orientation.signs 7 0x70a66082b76265a7b7a5b2a575a2)) = box30498_7_gram31_run0 := by decide +kernel

private theorem box30498_7_gram31_run : box30498_7_gram30_left.bind (run row30498Orientation.signs 7 0x70a66082b76265a7b7a5b2a575a2) = box30498_7_gram31_run0 :=
  box30498_7_gram31_run0_eq

private def box30498_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram31_run0 0 0 2 10 (-79145591760654) false).map Grid.toRows)
private def box30498_7_gram31_left : Option (Grid 12) := box30498_7_gram31_leftRows.map Grid.ofRows
private theorem box30498_7_gram31_left_eq : splitChild? row30498Orientation.signs box30498_7_gram31_run0 0 0 2 10 (-79145591760654) false = box30498_7_gram31_left := by decide +kernel

private def box30498_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram31_run0 0 0 2 10 (-79145591760654) true).map Grid.toRows)
private def box30498_7_gram31_right : Option (Grid 12) := box30498_7_gram31_rightRows.map Grid.ofRows
private theorem box30498_7_gram31_right_eq : splitChild? row30498Orientation.signs box30498_7_gram31_run0 0 0 2 10 (-79145591760654) true = box30498_7_gram31_right := by decide +kernel

private def box30498_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram31_left.bind (run row30498Orientation.signs 32 0x72b6b2a6b27676b5ba95b795a9759574a9545471712095b7549774a571a521a5b795a1949574547195b7549774a5b795a9759175b79471949574547195b7549774a5b4759175b7947194547195b7549774a5b475a1759175b79471945471549774a5b475917571945471549774a5917554717120549791a42150a12095b7a975b76570a250a2a0827562215095b782a5b76576a275a265a250a2a082a072))).map Grid.toRows)
private def box30498_7_gram32_run0 : Option (Grid 12) := box30498_7_gram32_run0Rows.map Grid.ofRows
private theorem box30498_7_gram32_run0_eq : (box30498_7_gram31_left.bind (run row30498Orientation.signs 32 0x72b6b2a6b27676b5ba95b795a9759574a9545471712095b7549774a571a521a5b795a1949574547195b7549774a5b795a9759175b79471949574547195b7549774a5b4759175b7947194547195b7549774a5b475a1759175b79471945471549774a5b475917571945471549774a5917554717120549791a42150a12095b7a975b76570a250a2a0827562215095b782a5b76576a275a265a250a2a082a072)) = box30498_7_gram32_run0 := by decide +kernel

private def box30498_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram32_run0.bind (run row30498Orientation.signs 32 0x72b6b2a6b27676b5ba95b795a9759574a9545471712095b7549774a571a521a5b795a1949574547195b7549774a5b795a9759175b79471949574547195b7549774a5b4759175b7947194547195b7549774a5b475a1759175b79471945471))).map Grid.toRows)
private def box30498_7_gram32_run32 : Option (Grid 12) := box30498_7_gram32_run32Rows.map Grid.ofRows
private theorem box30498_7_gram32_run32_eq : (box30498_7_gram32_run0.bind (run row30498Orientation.signs 32 0x72b6b2a6b27676b5ba95b795a9759574a9545471712095b7549774a571a521a5b795a1949574547195b7549774a5b795a9759175b79471949574547195b7549774a5b4759175b7947194547195b7549774a5b475a1759175b79471945471)) = box30498_7_gram32_run32 := by decide +kernel

private def box30498_7_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram32_run32.bind (run row30498Orientation.signs 15 0x72b6b2a6b27676b5ba95b795a9759574a9545471712095b7549774a571a5))).map Grid.toRows)
private def box30498_7_gram32_run64 : Option (Grid 12) := box30498_7_gram32_run64Rows.map Grid.ofRows
private theorem box30498_7_gram32_run64_eq : (box30498_7_gram32_run32.bind (run row30498Orientation.signs 15 0x72b6b2a6b27676b5ba95b795a9759574a9545471712095b7549774a571a5)) = box30498_7_gram32_run64 := by decide +kernel

private theorem box30498_7_gram32_run : box30498_7_gram31_left.bind (run row30498Orientation.signs 79 0x72b6b2a6b27676b5ba95b795a9759574a9545471712095b7549774a571a521a5b795a1949574547195b7549774a5b795a9759175b79471949574547195b7549774a5b4759175b7947194547195b7549774a5b475a1759175b79471945471549774a5b475917571945471549774a5917554717120549791a42150a12095b7a975b76570a250a2a0827562215095b782a5b76576a275a265a250a2a082a072) = box30498_7_gram32_run64 :=
  run_from_eq row30498Orientation.signs 32 47 0x72b6b2a6b27676b5ba95b795a9759574a9545471712095b7549774a571a521a5b795a1949574547195b7549774a5b795a9759175b79471949574547195b7549774a5b4759175b7947194547195b7549774a5b475a1759175b79471945471549774a5b475917571945471549774a5917554717120549791a42150a12095b7a975b76570a250a2a0827562215095b782a5b76576a275a265a250a2a082a072 box30498_7_gram32_run0_eq (run_from_eq row30498Orientation.signs 32 15 0x72b6b2a6b27676b5ba95b795a9759574a9545471712095b7549774a571a521a5b795a1949574547195b7549774a5b795a9759175b79471949574547195b7549774a5b4759175b7947194547195b7549774a5b475a1759175b79471945471 box30498_7_gram32_run32_eq (box30498_7_gram32_run64_eq))

def box30498_7_gram32 : Tree 12 := .close 79 0x72b6b2a6b27676b5ba95b795a9759574a9545471712095b7549774a571a521a5b795a1949574547195b7549774a5b795a9759175b79471949574547195b7549774a5b4759175b7947194547195b7549774a5b475a1759175b79471945471549774a5b475917571945471549774a5917554717120549791a42150a12095b7a975b76570a250a2a0827562215095b782a5b76576a275a265a250a2a082a072
private theorem box30498_7_gram32_checked : box30498_7_gram32.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram32_run (by decide +kernel)

private def box30498_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram31_right.bind (run row30498Orientation.signs 24 0xa15461525471712074a521a5a154547174a55471712054a1215070a250a2a0827562a152215082a576a265a250a2a072))).map Grid.toRows)
private def box30498_7_gram33_run0 : Option (Grid 12) := box30498_7_gram33_run0Rows.map Grid.ofRows
private theorem box30498_7_gram33_run0_eq : (box30498_7_gram31_right.bind (run row30498Orientation.signs 24 0xa15461525471712074a521a5a154547174a55471712054a1215070a250a2a0827562a152215082a576a265a250a2a072)) = box30498_7_gram33_run0 := by decide +kernel

private theorem box30498_7_gram33_run : box30498_7_gram31_right.bind (run row30498Orientation.signs 24 0xa15461525471712074a521a5a154547174a55471712054a1215070a250a2a0827562a152215082a576a265a250a2a072) = box30498_7_gram33_run0 :=
  box30498_7_gram33_run0_eq

private def box30498_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram33_run0 0 0 5 10 (70400456195904) false).map Grid.toRows)
private def box30498_7_gram33_left : Option (Grid 12) := box30498_7_gram33_leftRows.map Grid.ofRows
private theorem box30498_7_gram33_left_eq : splitChild? row30498Orientation.signs box30498_7_gram33_run0 0 0 5 10 (70400456195904) false = box30498_7_gram33_left := by decide +kernel

private def box30498_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram33_run0 0 0 5 10 (70400456195904) true).map Grid.toRows)
private def box30498_7_gram33_right : Option (Grid 12) := box30498_7_gram33_rightRows.map Grid.ofRows
private theorem box30498_7_gram33_right_eq : splitChild? row30498Orientation.signs box30498_7_gram33_run0 0 0 5 10 (70400456195904) true = box30498_7_gram33_right := by decide +kernel

private def box30498_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram33_left.bind (run row30498Orientation.signs 32 0x219797a692a696b57195a9759675917571b491a4b7949574a95454a254714251928095b7b497549798a574a5a975b4759275b1759075b765b7949574756254717120421095b754b7b49774a582a521a540a5b475b765a15465a250a2a152b761))).map Grid.toRows)
private def box30498_7_gram34_run0 : Option (Grid 12) := box30498_7_gram34_run0Rows.map Grid.ofRows
private theorem box30498_7_gram34_run0_eq : (box30498_7_gram33_left.bind (run row30498Orientation.signs 32 0x219797a692a696b57195a9759675917571b491a4b7949574a95454a254714251928095b7b497549798a574a5a975b4759275b1759075b765b7949574756254717120421095b754b7b49774a582a521a540a5b475b765a15465a250a2a152b761)) = box30498_7_gram34_run0 := by decide +kernel

private def box30498_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram34_run0.bind (run row30498Orientation.signs 16 0x219797a692a696b57195a9759675917571b491a4b7949574a95454a254714251))).map Grid.toRows)
private def box30498_7_gram34_run32 : Option (Grid 12) := box30498_7_gram34_run32Rows.map Grid.ofRows
private theorem box30498_7_gram34_run32_eq : (box30498_7_gram34_run0.bind (run row30498Orientation.signs 16 0x219797a692a696b57195a9759675917571b491a4b7949574a95454a254714251)) = box30498_7_gram34_run32 := by decide +kernel

private theorem box30498_7_gram34_run : box30498_7_gram33_left.bind (run row30498Orientation.signs 48 0x219797a692a696b57195a9759675917571b491a4b7949574a95454a254714251928095b7b497549798a574a5a975b4759275b1759075b765b7949574756254717120421095b754b7b49774a582a521a540a5b475b765a15465a250a2a152b761) = box30498_7_gram34_run32 :=
  run_from_eq row30498Orientation.signs 32 16 0x219797a692a696b57195a9759675917571b491a4b7949574a95454a254714251928095b7b497549798a574a5a975b4759275b1759075b765b7949574756254717120421095b754b7b49774a582a521a540a5b475b765a15465a250a2a152b761 box30498_7_gram34_run0_eq (box30498_7_gram34_run32_eq)

def box30498_7_gram34 : Tree 12 := .close 48 0x219797a692a696b57195a9759675917571b491a4b7949574a95454a254714251928095b7b497549798a574a5a975b4759275b1759075b765b7949574756254717120421095b754b7b49774a582a521a540a5b475b765a15465a250a2a152b761
private theorem box30498_7_gram34_checked : box30498_7_gram34.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram34_run (by decide +kernel)

private def box30498_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram33_right.bind (run row30498Orientation.signs 32 0x928492749783987384a29842974284514251812054b792a7b49792a696b584a574a542a581a521a5b795a9759675b4759574a954a1545471425195b7549774a571a521a5b794a1945471712095b7549787a574a521a5a975b4759175b765a154807370a2a082b76275625471712095b7b7a587a574a582a521a5b765b26565a2))).map Grid.toRows)
private def box30498_7_gram35_run0 : Option (Grid 12) := box30498_7_gram35_run0Rows.map Grid.ofRows
private theorem box30498_7_gram35_run0_eq : (box30498_7_gram33_right.bind (run row30498Orientation.signs 32 0x928492749783987384a29842974284514251812054b792a7b49792a696b584a574a542a581a521a5b795a9759675b4759574a954a1545471425195b7549774a571a521a5b794a1945471712095b7549787a574a521a5a975b4759175b765a154807370a2a082b76275625471712095b7b7a587a574a582a521a5b765b26565a2)) = box30498_7_gram35_run0 := by decide +kernel

private def box30498_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram35_run0.bind (run row30498Orientation.signs 32 0x928492749783987384a29842974284514251812054b792a7b49792a696b584a574a542a581a521a5b795a9759675b4759574a954a1545471425195b7549774a5))).map Grid.toRows)
private def box30498_7_gram35_run32 : Option (Grid 12) := box30498_7_gram35_run32Rows.map Grid.ofRows
private theorem box30498_7_gram35_run32_eq : (box30498_7_gram35_run0.bind (run row30498Orientation.signs 32 0x928492749783987384a29842974284514251812054b792a7b49792a696b584a574a542a581a521a5b795a9759675b4759574a954a1545471425195b7549774a5)) = box30498_7_gram35_run32 := by decide +kernel

private theorem box30498_7_gram35_run : box30498_7_gram33_right.bind (run row30498Orientation.signs 64 0x928492749783987384a29842974284514251812054b792a7b49792a696b584a574a542a581a521a5b795a9759675b4759574a954a1545471425195b7549774a571a521a5b794a1945471712095b7549787a574a521a5a975b4759175b765a154807370a2a082b76275625471712095b7b7a587a574a582a521a5b765b26565a2) = box30498_7_gram35_run32 :=
  run_from_eq row30498Orientation.signs 32 32 0x928492749783987384a29842974284514251812054b792a7b49792a696b584a574a542a581a521a5b795a9759675b4759574a954a1545471425195b7549774a571a521a5b794a1945471712095b7549787a574a521a5a975b4759175b765a154807370a2a082b76275625471712095b7b7a587a574a582a521a5b765b26565a2 box30498_7_gram35_run0_eq (box30498_7_gram35_run32_eq)

def box30498_7_gram35 : Tree 12 := .close 64 0x928492749783987384a29842974284514251812054b792a7b49792a696b584a574a542a581a521a5b795a9759675b4759574a954a1545471425195b7549774a571a521a5b794a1945471712095b7549787a574a521a5a975b4759175b765a154807370a2a082b76275625471712095b7b7a587a574a582a521a5b765b26565a2
private theorem box30498_7_gram35_checked : box30498_7_gram35.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram35_run (by decide +kernel)

def box30498_7_gram33 : Tree 12 := .split 24 0xa15461525471712074a521a5a154547174a55471712054a1215070a250a2a0827562a152215082a576a265a250a2a072 5 10 (70400456195904) box30498_7_gram34 box30498_7_gram35
private theorem box30498_7_gram33_checked : box30498_7_gram33.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram33_run box30498_7_gram33_left_eq box30498_7_gram33_right_eq box30498_7_gram34_checked box30498_7_gram35_checked

def box30498_7_gram31 : Tree 12 := .split 7 0x70a66082b76265a7b7a5b2a575a2 2 10 (-79145591760654) box30498_7_gram32 box30498_7_gram33
private theorem box30498_7_gram31_checked : box30498_7_gram31.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box30498_7_gram31_run box30498_7_gram31_left_eq box30498_7_gram31_right_eq box30498_7_gram32_checked box30498_7_gram33_checked

private def box30498_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram30_right.bind (run row30498Orientation.signs 1 0x70a6))).map Grid.toRows)
private def box30498_7_gram36_run0 : Option (Grid 12) := box30498_7_gram36_run0Rows.map Grid.ofRows
private theorem box30498_7_gram36_run0_eq : (box30498_7_gram30_right.bind (run row30498Orientation.signs 1 0x70a6)) = box30498_7_gram36_run0 := by decide +kernel

private theorem box30498_7_gram36_run : box30498_7_gram30_right.bind (run row30498Orientation.signs 1 0x70a6) = box30498_7_gram36_run0 :=
  box30498_7_gram36_run0_eq

private def box30498_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram36_run0 0 0 2 10 (-79145591760654) false).map Grid.toRows)
private def box30498_7_gram36_left : Option (Grid 12) := box30498_7_gram36_leftRows.map Grid.ofRows
private theorem box30498_7_gram36_left_eq : splitChild? row30498Orientation.signs box30498_7_gram36_run0 0 0 2 10 (-79145591760654) false = box30498_7_gram36_left := by decide +kernel

private def box30498_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram36_run0 0 0 2 10 (-79145591760654) true).map Grid.toRows)
private def box30498_7_gram36_right : Option (Grid 12) := box30498_7_gram36_rightRows.map Grid.ofRows
private theorem box30498_7_gram36_right_eq : splitChild? row30498Orientation.signs box30498_7_gram36_run0 0 0 2 10 (-79145591760654) true = box30498_7_gram36_right := by decide +kernel

private def box30498_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram36_left.bind (run row30498Orientation.signs 4 0x65a776a275a2a072))).map Grid.toRows)
private def box30498_7_gram37_run0 : Option (Grid 12) := box30498_7_gram37_run0Rows.map Grid.ofRows
private theorem box30498_7_gram37_run0_eq : (box30498_7_gram36_left.bind (run row30498Orientation.signs 4 0x65a776a275a2a072)) = box30498_7_gram37_run0 := by decide +kernel

private theorem box30498_7_gram37_run : box30498_7_gram36_left.bind (run row30498Orientation.signs 4 0x65a776a275a2a072) = box30498_7_gram37_run0 :=
  box30498_7_gram37_run0_eq

private def box30498_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram37_run0 0 0 5 10 (90101998085154) false).map Grid.toRows)
private def box30498_7_gram37_left : Option (Grid 12) := box30498_7_gram37_leftRows.map Grid.ofRows
private theorem box30498_7_gram37_left_eq : splitChild? row30498Orientation.signs box30498_7_gram37_run0 0 0 5 10 (90101998085154) false = box30498_7_gram37_left := by decide +kernel

private def box30498_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram37_run0 0 0 5 10 (90101998085154) true).map Grid.toRows)
private def box30498_7_gram37_right : Option (Grid 12) := box30498_7_gram37_rightRows.map Grid.ofRows
private theorem box30498_7_gram37_right_eq : splitChild? row30498Orientation.signs box30498_7_gram37_run0 0 0 5 10 (90101998085154) true = box30498_7_gram37_right := by decide +kernel

private def box30498_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram37_left.bind (run row30498Orientation.signs 16 0x405171205497215095b770a250a2a082b7627562b052b7a5b2a582a5b26565a2))).map Grid.toRows)
private def box30498_7_gram38_run0 : Option (Grid 12) := box30498_7_gram38_run0Rows.map Grid.ofRows
private theorem box30498_7_gram38_run0_eq : (box30498_7_gram37_left.bind (run row30498Orientation.signs 16 0x405171205497215095b770a250a2a082b7627562b052b7a5b2a582a5b26565a2)) = box30498_7_gram38_run0 := by decide +kernel

private theorem box30498_7_gram38_run : box30498_7_gram37_left.bind (run row30498Orientation.signs 16 0x405171205497215095b770a250a2a082b7627562b052b7a5b2a582a5b26565a2) = box30498_7_gram38_run0 :=
  box30498_7_gram38_run0_eq

private def box30498_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram38_run0 0 0 2 10 (-84945490789442) false).map Grid.toRows)
private def box30498_7_gram38_left : Option (Grid 12) := box30498_7_gram38_leftRows.map Grid.ofRows
private theorem box30498_7_gram38_left_eq : splitChild? row30498Orientation.signs box30498_7_gram38_run0 0 0 2 10 (-84945490789442) false = box30498_7_gram38_left := by decide +kernel

private def box30498_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram38_run0 0 0 2 10 (-84945490789442) true).map Grid.toRows)
private def box30498_7_gram38_right : Option (Grid 12) := box30498_7_gram38_rightRows.map Grid.ofRows
private theorem box30498_7_gram38_right_eq : splitChild? row30498Orientation.signs box30498_7_gram38_run0 0 0 2 10 (-84945490789442) true = box30498_7_gram38_right := by decide +kernel

private def box30498_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram38_left.bind (run row30498Orientation.signs 19 0xa0544051504154a0541040ba54b7b497b0a5ba75b76576a275a265a2b0a250a2a082a072ba62))).map Grid.toRows)
private def box30498_7_gram39_run0 : Option (Grid 12) := box30498_7_gram39_run0Rows.map Grid.ofRows
private theorem box30498_7_gram39_run0_eq : (box30498_7_gram38_left.bind (run row30498Orientation.signs 19 0xa0544051504154a0541040ba54b7b497b0a5ba75b76576a275a265a2b0a250a2a082a072ba62)) = box30498_7_gram39_run0 := by decide +kernel

private theorem box30498_7_gram39_run : box30498_7_gram38_left.bind (run row30498Orientation.signs 19 0xa0544051504154a0541040ba54b7b497b0a5ba75b76576a275a265a2b0a250a2a082a072ba62) = box30498_7_gram39_run0 :=
  box30498_7_gram39_run0_eq

def box30498_7_gram39 : Tree 12 := .close 19 0xa0544051504154a0541040ba54b7b497b0a5ba75b76576a275a265a2b0a250a2a082a072ba62
private theorem box30498_7_gram39_checked : box30498_7_gram39.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram39_run (by decide +kernel)

private def box30498_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram38_right.bind (run row30498Orientation.signs 27 0xb0a5b0a450a4a054ba62b052b4715471405150417120541040ba54b7b497ba75b175b765b26576a275a265a2b0a270a250a2a072ba62))).map Grid.toRows)
private def box30498_7_gram40_run0 : Option (Grid 12) := box30498_7_gram40_run0Rows.map Grid.ofRows
private theorem box30498_7_gram40_run0_eq : (box30498_7_gram38_right.bind (run row30498Orientation.signs 27 0xb0a5b0a450a4a054ba62b052b4715471405150417120541040ba54b7b497ba75b175b765b26576a275a265a2b0a270a250a2a072ba62)) = box30498_7_gram40_run0 := by decide +kernel

private theorem box30498_7_gram40_run : box30498_7_gram38_right.bind (run row30498Orientation.signs 27 0xb0a5b0a450a4a054ba62b052b4715471405150417120541040ba54b7b497ba75b175b765b26576a275a265a2b0a270a250a2a072ba62) = box30498_7_gram40_run0 :=
  box30498_7_gram40_run0_eq

def box30498_7_gram40 : Tree 12 := .close 27 0xb0a5b0a450a4a054ba62b052b4715471405150417120541040ba54b7b497ba75b175b765b26576a275a265a2b0a270a250a2a072ba62
private theorem box30498_7_gram40_checked : box30498_7_gram40.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram40_run (by decide +kernel)

def box30498_7_gram38 : Tree 12 := .split 16 0x405171205497215095b770a250a2a082b7627562b052b7a5b2a582a5b26565a2 2 10 (-84945490789442) box30498_7_gram39 box30498_7_gram40
private theorem box30498_7_gram38_checked : box30498_7_gram38.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box30498_7_gram38_run box30498_7_gram38_left_eq box30498_7_gram38_right_eq box30498_7_gram39_checked box30498_7_gram40_checked

private def box30498_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram37_right.bind (run row30498Orientation.signs 11 0x4051549795b7a082b762b052b7a5b2a582a575a250a2))).map Grid.toRows)
private def box30498_7_gram41_run0 : Option (Grid 12) := box30498_7_gram41_run0Rows.map Grid.ofRows
private theorem box30498_7_gram41_run0_eq : (box30498_7_gram37_right.bind (run row30498Orientation.signs 11 0x4051549795b7a082b762b052b7a5b2a582a575a250a2)) = box30498_7_gram41_run0 := by decide +kernel

private theorem box30498_7_gram41_run : box30498_7_gram37_right.bind (run row30498Orientation.signs 11 0x4051549795b7a082b762b052b7a5b2a582a575a250a2) = box30498_7_gram41_run0 :=
  box30498_7_gram41_run0_eq

private def box30498_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram41_run0 0 0 2 10 (-84945490789442) false).map Grid.toRows)
private def box30498_7_gram41_left : Option (Grid 12) := box30498_7_gram41_leftRows.map Grid.ofRows
private theorem box30498_7_gram41_left_eq : splitChild? row30498Orientation.signs box30498_7_gram41_run0 0 0 2 10 (-84945490789442) false = box30498_7_gram41_left := by decide +kernel

private def box30498_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram41_run0 0 0 2 10 (-84945490789442) true).map Grid.toRows)
private def box30498_7_gram41_right : Option (Grid 12) := box30498_7_gram41_rightRows.map Grid.ofRows
private theorem box30498_7_gram41_right_eq : splitChild? row30498Orientation.signs box30498_7_gram41_run0 0 0 2 10 (-84945490789442) true = box30498_7_gram41_right := by decide +kernel

private def box30498_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram41_left.bind (run row30498Orientation.signs 17 0xb0a4b0524051504140ba54b7b497ba75b765b26576a275a265a2b0a250a2a072ba62))).map Grid.toRows)
private def box30498_7_gram42_run0 : Option (Grid 12) := box30498_7_gram42_run0Rows.map Grid.ofRows
private theorem box30498_7_gram42_run0_eq : (box30498_7_gram41_left.bind (run row30498Orientation.signs 17 0xb0a4b0524051504140ba54b7b497ba75b765b26576a275a265a2b0a250a2a072ba62)) = box30498_7_gram42_run0 := by decide +kernel

private theorem box30498_7_gram42_run : box30498_7_gram41_left.bind (run row30498Orientation.signs 17 0xb0a4b0524051504140ba54b7b497ba75b765b26576a275a265a2b0a250a2a072ba62) = box30498_7_gram42_run0 :=
  box30498_7_gram42_run0_eq

def box30498_7_gram42 : Tree 12 := .close 17 0xb0a4b0524051504140ba54b7b497ba75b765b26576a275a265a2b0a250a2a072ba62
private theorem box30498_7_gram42_checked : box30498_7_gram42.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram42_run (by decide +kernel)

private def box30498_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram41_right.bind (run row30498Orientation.signs 32 0x7042405142a0421050a8549742a640a66475a0b4807387a270a26072b0526052405150412150541040ba95b754b7b49782a5ba75b765b265b06576a275a265a250a2a072))).map Grid.toRows)
private def box30498_7_gram43_run0 : Option (Grid 12) := box30498_7_gram43_run0Rows.map Grid.ofRows
private theorem box30498_7_gram43_run0_eq : (box30498_7_gram41_right.bind (run row30498Orientation.signs 32 0x7042405142a0421050a8549742a640a66475a0b4807387a270a26072b0526052405150412150541040ba95b754b7b49782a5ba75b765b265b06576a275a265a250a2a072)) = box30498_7_gram43_run0 := by decide +kernel

private def box30498_7_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram43_run0.bind (run row30498Orientation.signs 2 0x70424051))).map Grid.toRows)
private def box30498_7_gram43_run32 : Option (Grid 12) := box30498_7_gram43_run32Rows.map Grid.ofRows
private theorem box30498_7_gram43_run32_eq : (box30498_7_gram43_run0.bind (run row30498Orientation.signs 2 0x70424051)) = box30498_7_gram43_run32 := by decide +kernel

private theorem box30498_7_gram43_run : box30498_7_gram41_right.bind (run row30498Orientation.signs 34 0x7042405142a0421050a8549742a640a66475a0b4807387a270a26072b0526052405150412150541040ba95b754b7b49782a5ba75b765b265b06576a275a265a250a2a072) = box30498_7_gram43_run32 :=
  run_from_eq row30498Orientation.signs 32 2 0x7042405142a0421050a8549742a640a66475a0b4807387a270a26072b0526052405150412150541040ba95b754b7b49782a5ba75b765b265b06576a275a265a250a2a072 box30498_7_gram43_run0_eq (box30498_7_gram43_run32_eq)

def box30498_7_gram43 : Tree 12 := .close 34 0x7042405142a0421050a8549742a640a66475a0b4807387a270a26072b0526052405150412150541040ba95b754b7b49782a5ba75b765b265b06576a275a265a250a2a072
private theorem box30498_7_gram43_checked : box30498_7_gram43.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram43_run (by decide +kernel)

def box30498_7_gram41 : Tree 12 := .split 11 0x4051549795b7a082b762b052b7a5b2a582a575a250a2 2 10 (-84945490789442) box30498_7_gram42 box30498_7_gram43
private theorem box30498_7_gram41_checked : box30498_7_gram41.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram37_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram41_run box30498_7_gram41_left_eq box30498_7_gram41_right_eq box30498_7_gram42_checked box30498_7_gram43_checked

def box30498_7_gram37 : Tree 12 := .split 4 0x65a776a275a2a072 5 10 (90101998085154) box30498_7_gram38 box30498_7_gram41
private theorem box30498_7_gram37_checked : box30498_7_gram37.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box30498_7_gram37_run box30498_7_gram37_left_eq box30498_7_gram37_right_eq box30498_7_gram38_checked box30498_7_gram41_checked

private def box30498_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram36_right.bind (run row30498Orientation.signs 4 0xa08265a782a575a2))).map Grid.toRows)
private def box30498_7_gram44_run0 : Option (Grid 12) := box30498_7_gram44_run0Rows.map Grid.ofRows
private theorem box30498_7_gram44_run0_eq : (box30498_7_gram36_right.bind (run row30498Orientation.signs 4 0xa08265a782a575a2)) = box30498_7_gram44_run0 := by decide +kernel

private theorem box30498_7_gram44_run : box30498_7_gram36_right.bind (run row30498Orientation.signs 4 0xa08265a782a575a2) = box30498_7_gram44_run0 :=
  box30498_7_gram44_run0_eq

private def box30498_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram44_run0 0 0 5 10 (90101998085154) false).map Grid.toRows)
private def box30498_7_gram44_left : Option (Grid 12) := box30498_7_gram44_leftRows.map Grid.ofRows
private theorem box30498_7_gram44_left_eq : splitChild? row30498Orientation.signs box30498_7_gram44_run0 0 0 5 10 (90101998085154) false = box30498_7_gram44_left := by decide +kernel

private def box30498_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram44_run0 0 0 5 10 (90101998085154) true).map Grid.toRows)
private def box30498_7_gram44_right : Option (Grid 12) := box30498_7_gram44_rightRows.map Grid.ofRows
private theorem box30498_7_gram44_right_eq : splitChild? row30498Orientation.signs box30498_7_gram44_run0 0 0 5 10 (90101998085154) true = box30498_7_gram44_right := by decide +kernel

private def box30498_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram44_left.bind (run row30498Orientation.signs 11 0x71202150a12070a250a2a082b762215082a5b26550a2))).map Grid.toRows)
private def box30498_7_gram45_run0 : Option (Grid 12) := box30498_7_gram45_run0Rows.map Grid.ofRows
private theorem box30498_7_gram45_run0_eq : (box30498_7_gram44_left.bind (run row30498Orientation.signs 11 0x71202150a12070a250a2a082b762215082a5b26550a2)) = box30498_7_gram45_run0 := by decide +kernel

private theorem box30498_7_gram45_run : box30498_7_gram44_left.bind (run row30498Orientation.signs 11 0x71202150a12070a250a2a082b762215082a5b26550a2) = box30498_7_gram45_run0 :=
  box30498_7_gram45_run0_eq

private def box30498_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram45_run0 0 0 2 10 (-73345692731867) false).map Grid.toRows)
private def box30498_7_gram45_left : Option (Grid 12) := box30498_7_gram45_leftRows.map Grid.ofRows
private theorem box30498_7_gram45_left_eq : splitChild? row30498Orientation.signs box30498_7_gram45_run0 0 0 2 10 (-73345692731867) false = box30498_7_gram45_left := by decide +kernel

private def box30498_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram45_run0 0 0 2 10 (-73345692731867) true).map Grid.toRows)
private def box30498_7_gram45_right : Option (Grid 12) := box30498_7_gram45_rightRows.map Grid.ofRows
private theorem box30498_7_gram45_right_eq : splitChild? row30498Orientation.signs box30498_7_gram45_run0 0 0 2 10 (-73345692731867) true = box30498_7_gram45_right := by decide +kernel

private def box30498_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram45_left.bind (run row30498Orientation.signs 24 0x821081a521a5a1b4a1548073a152b47154712150712054b7b49782a5ba75b175b76587a276a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_7_gram46_run0 : Option (Grid 12) := box30498_7_gram46_run0Rows.map Grid.ofRows
private theorem box30498_7_gram46_run0_eq : (box30498_7_gram45_left.bind (run row30498Orientation.signs 24 0x821081a521a5a1b4a1548073a152b47154712150712054b7b49782a5ba75b175b76587a276a275a265a270a250a2a082)) = box30498_7_gram46_run0 := by decide +kernel

private theorem box30498_7_gram46_run : box30498_7_gram45_left.bind (run row30498Orientation.signs 24 0x821081a521a5a1b4a1548073a152b47154712150712054b7b49782a5ba75b175b76587a276a275a265a270a250a2a082) = box30498_7_gram46_run0 :=
  box30498_7_gram46_run0_eq

def box30498_7_gram46 : Tree 12 := .close 24 0x821081a521a5a1b4a1548073a152b47154712150712054b7b49782a5ba75b175b76587a276a275a265a270a250a2a082
private theorem box30498_7_gram46_checked : box30498_7_gram46.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram46_run (by decide +kernel)

private def box30498_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram45_right.bind (run row30498Orientation.signs 31 0xa054547140515041712040bab497549721a5b0a270a250a2a082ba62b7627562a152b052b471215095b782a5b175b765b265807387a276a275a265a250a2))).map Grid.toRows)
private def box30498_7_gram47_run0 : Option (Grid 12) := box30498_7_gram47_run0Rows.map Grid.ofRows
private theorem box30498_7_gram47_run0_eq : (box30498_7_gram45_right.bind (run row30498Orientation.signs 31 0xa054547140515041712040bab497549721a5b0a270a250a2a082ba62b7627562a152b052b471215095b782a5b175b765b265807387a276a275a265a250a2)) = box30498_7_gram47_run0 := by decide +kernel

private theorem box30498_7_gram47_run : box30498_7_gram45_right.bind (run row30498Orientation.signs 31 0xa054547140515041712040bab497549721a5b0a270a250a2a082ba62b7627562a152b052b471215095b782a5b175b765b265807387a276a275a265a250a2) = box30498_7_gram47_run0 :=
  box30498_7_gram47_run0_eq

def box30498_7_gram47 : Tree 12 := .close 31 0xa054547140515041712040bab497549721a5b0a270a250a2a082ba62b7627562a152b052b471215095b782a5b175b765b265807387a276a275a265a250a2
private theorem box30498_7_gram47_checked : box30498_7_gram47.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram45_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram47_run (by decide +kernel)

def box30498_7_gram45 : Tree 12 := .split 11 0x71202150a12070a250a2a082b762215082a5b26550a2 2 10 (-73345692731867) box30498_7_gram46 box30498_7_gram47
private theorem box30498_7_gram45_checked : box30498_7_gram45.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box30498_7_gram45_run box30498_7_gram45_left_eq box30498_7_gram45_right_eq box30498_7_gram46_checked box30498_7_gram47_checked

private def box30498_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram44_right.bind (run row30498Orientation.signs 3 0xb76282a5b265))).map Grid.toRows)
private def box30498_7_gram48_run0 : Option (Grid 12) := box30498_7_gram48_run0Rows.map Grid.ofRows
private theorem box30498_7_gram48_run0_eq : (box30498_7_gram44_right.bind (run row30498Orientation.signs 3 0xb76282a5b265)) = box30498_7_gram48_run0 := by decide +kernel

private theorem box30498_7_gram48_run : box30498_7_gram44_right.bind (run row30498Orientation.signs 3 0xb76282a5b265) = box30498_7_gram48_run0 :=
  box30498_7_gram48_run0_eq

private def box30498_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram48_run0 0 0 2 10 (-73345692731867) false).map Grid.toRows)
private def box30498_7_gram48_left : Option (Grid 12) := box30498_7_gram48_leftRows.map Grid.ofRows
private theorem box30498_7_gram48_left_eq : splitChild? row30498Orientation.signs box30498_7_gram48_run0 0 0 2 10 (-73345692731867) false = box30498_7_gram48_left := by decide +kernel

private def box30498_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_7_gram48_run0 0 0 2 10 (-73345692731867) true).map Grid.toRows)
private def box30498_7_gram48_right : Option (Grid 12) := box30498_7_gram48_rightRows.map Grid.ofRows
private theorem box30498_7_gram48_right_eq : splitChild? row30498Orientation.signs box30498_7_gram48_run0 0 0 2 10 (-73345692731867) true = box30498_7_gram48_right := by decide +kernel

private def box30498_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram48_left.bind (run row30498Orientation.signs 32 0x50a4a0824051504154a0541040bab4975497807387a2b0a250a2a082ba62b762b052405195b754b7b49782a5b765b265807387a276a275a265a270a250a2a072))).map Grid.toRows)
private def box30498_7_gram49_run0 : Option (Grid 12) := box30498_7_gram49_run0Rows.map Grid.ofRows
private theorem box30498_7_gram49_run0_eq : (box30498_7_gram48_left.bind (run row30498Orientation.signs 32 0x50a4a0824051504154a0541040bab4975497807387a2b0a250a2a082ba62b762b052405195b754b7b49782a5b765b265807387a276a275a265a270a250a2a072)) = box30498_7_gram49_run0 := by decide +kernel

private theorem box30498_7_gram49_run : box30498_7_gram48_left.bind (run row30498Orientation.signs 32 0x50a4a0824051504154a0541040bab4975497807387a2b0a250a2a082ba62b762b052405195b754b7b49782a5b765b265807387a276a275a265a270a250a2a072) = box30498_7_gram49_run0 :=
  box30498_7_gram49_run0_eq

def box30498_7_gram49 : Tree 12 := .close 32 0x50a4a0824051504154a0541040bab4975497807387a2b0a250a2a082ba62b762b052405195b754b7b49782a5b765b265807387a276a275a265a270a250a2a072
private theorem box30498_7_gram49_checked : box30498_7_gram49.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram48_left = true :=
  Tree.checkToFrom_close_eq box30498_7_gram49_run (by decide +kernel)

private def box30498_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_7_gram48_right.bind (run row30498Orientation.signs 28 0x50a440515041541040bab4975497ba75b0a250a2a082ba62b762b052405195b754b7b49782a5b765b265807387a276a275a265a250a2a082))).map Grid.toRows)
private def box30498_7_gram50_run0 : Option (Grid 12) := box30498_7_gram50_run0Rows.map Grid.ofRows
private theorem box30498_7_gram50_run0_eq : (box30498_7_gram48_right.bind (run row30498Orientation.signs 28 0x50a440515041541040bab4975497ba75b0a250a2a082ba62b762b052405195b754b7b49782a5b765b265807387a276a275a265a250a2a082)) = box30498_7_gram50_run0 := by decide +kernel

private theorem box30498_7_gram50_run : box30498_7_gram48_right.bind (run row30498Orientation.signs 28 0x50a440515041541040bab4975497ba75b0a250a2a082ba62b762b052405195b754b7b49782a5b765b265807387a276a275a265a250a2a082) = box30498_7_gram50_run0 :=
  box30498_7_gram50_run0_eq

def box30498_7_gram50 : Tree 12 := .close 28 0x50a440515041541040bab4975497ba75b0a250a2a082ba62b762b052405195b754b7b49782a5b765b265807387a276a275a265a250a2a082
private theorem box30498_7_gram50_checked : box30498_7_gram50.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box30498_7_gram50_run (by decide +kernel)

def box30498_7_gram48 : Tree 12 := .split 3 0xb76282a5b265 2 10 (-73345692731867) box30498_7_gram49 box30498_7_gram50
private theorem box30498_7_gram48_checked : box30498_7_gram48.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram48_run box30498_7_gram48_left_eq box30498_7_gram48_right_eq box30498_7_gram49_checked box30498_7_gram50_checked

def box30498_7_gram44 : Tree 12 := .split 4 0xa08265a782a575a2 5 10 (90101998085154) box30498_7_gram45 box30498_7_gram48
private theorem box30498_7_gram44_checked : box30498_7_gram44.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram44_run box30498_7_gram44_left_eq box30498_7_gram44_right_eq box30498_7_gram45_checked box30498_7_gram48_checked

def box30498_7_gram36 : Tree 12 := .split 1 0x70a6 2 10 (-79145591760654) box30498_7_gram37 box30498_7_gram44
private theorem box30498_7_gram36_checked : box30498_7_gram36.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram36_run box30498_7_gram36_left_eq box30498_7_gram36_right_eq box30498_7_gram37_checked box30498_7_gram44_checked

def box30498_7_gram30 : Tree 12 := .split 3 0x876276a2a072 5 10 (80251227140529) box30498_7_gram31 box30498_7_gram36
private theorem box30498_7_gram30_checked : box30498_7_gram30.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram30_run box30498_7_gram30_left_eq box30498_7_gram30_right_eq box30498_7_gram31_checked box30498_7_gram36_checked

def box30498_7_gram20 : Tree 12 := .split 0 0x0 2 10 (-90745389818229) box30498_7_gram21 box30498_7_gram30
theorem box30498_7_gram20_checked : box30498_7_gram20.checkToFrom row30498Orientation.signs (fun _ => false) box30498_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box30498_7_gram20_run box30498_7_gram20_left_eq box30498_7_gram20_right_eq box30498_7_gram21_checked box30498_7_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
