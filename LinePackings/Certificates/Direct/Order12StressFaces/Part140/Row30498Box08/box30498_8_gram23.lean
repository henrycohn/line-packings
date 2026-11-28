module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box08.Bounds

/-! # Gram checks for row 30498 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram22_left.bind (run row30498Orientation.signs 9 0xa38232a0a072607270a676a2a382a082a072))).map Grid.toRows)
private def box30498_8_gram23_run0 : Option (Grid 12) := box30498_8_gram23_run0Rows.map Grid.ofRows
private theorem box30498_8_gram23_run0_eq : (box30498_8_gram22_left.bind (run row30498Orientation.signs 9 0xa38232a0a072607270a676a2a382a082a072)) = box30498_8_gram23_run0 := by decide +kernel

private theorem box30498_8_gram23_run : box30498_8_gram22_left.bind (run row30498Orientation.signs 9 0xa38232a0a072607270a676a2a382a082a072) = box30498_8_gram23_run0 :=
  box30498_8_gram23_run0_eq

private def box30498_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram23_run0 0 0 5 10 (80215738635087) false).map Grid.toRows)
private def box30498_8_gram23_left : Option (Grid 12) := box30498_8_gram23_leftRows.map Grid.ofRows
private theorem box30498_8_gram23_left_eq : splitChild? row30498Orientation.signs box30498_8_gram23_run0 0 0 5 10 (80215738635087) false = box30498_8_gram23_left := by decide +kernel

private def box30498_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram23_run0 0 0 5 10 (80215738635087) true).map Grid.toRows)
private def box30498_8_gram23_right : Option (Grid 12) := box30498_8_gram23_rightRows.map Grid.ofRows
private theorem box30498_8_gram23_right_eq : splitChild? row30498Orientation.signs box30498_8_gram23_run0 0 0 5 10 (80215738635087) true = box30498_8_gram23_right := by decide +kernel

private def box30498_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram23_left.bind (run row30498Orientation.signs 4 0x65a050a8b7a5b2a5))).map Grid.toRows)
private def box30498_8_gram24_run0 : Option (Grid 12) := box30498_8_gram24_run0Rows.map Grid.ofRows
private theorem box30498_8_gram24_run0_eq : (box30498_8_gram23_left.bind (run row30498Orientation.signs 4 0x65a050a8b7a5b2a5)) = box30498_8_gram24_run0 := by decide +kernel

private theorem box30498_8_gram24_run : box30498_8_gram23_left.bind (run row30498Orientation.signs 4 0x65a050a8b7a5b2a5) = box30498_8_gram24_run0 :=
  box30498_8_gram24_run0_eq

private def box30498_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram24_run0 0 0 2 10 (-103116809605574) false).map Grid.toRows)
private def box30498_8_gram24_left : Option (Grid 12) := box30498_8_gram24_leftRows.map Grid.ofRows
private theorem box30498_8_gram24_left_eq : splitChild? row30498Orientation.signs box30498_8_gram24_run0 0 0 2 10 (-103116809605574) false = box30498_8_gram24_left := by decide +kernel

private def box30498_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram24_run0 0 0 2 10 (-103116809605574) true).map Grid.toRows)
private def box30498_8_gram24_right : Option (Grid 12) := box30498_8_gram24_rightRows.map Grid.ofRows
private theorem box30498_8_gram24_right_eq : splitChild? row30498Orientation.signs box30498_8_gram24_run0 0 0 2 10 (-103116809605574) true = box30498_8_gram24_right := by decide +kernel

private def box30498_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram24_left.bind (run row30498Orientation.signs 32 0x41a0a14040a66475a175a1b4a194a953608254714051ba6053a895b75497b175917571b47562b052a320712095b732a7b49765a2a382a0826072b76265a082a032a0215050a8b2a6b2a576a275a270a250a2a382a082a072))).map Grid.toRows)
private def box30498_8_gram25_run0 : Option (Grid 12) := box30498_8_gram25_run0Rows.map Grid.ofRows
private theorem box30498_8_gram25_run0_eq : (box30498_8_gram24_left.bind (run row30498Orientation.signs 32 0x41a0a14040a66475a175a1b4a194a953608254714051ba6053a895b75497b175917571b47562b052a320712095b732a7b49765a2a382a0826072b76265a082a032a0215050a8b2a6b2a576a275a270a250a2a382a082a072)) = box30498_8_gram25_run0 := by decide +kernel

private def box30498_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram25_run0.bind (run row30498Orientation.signs 12 0x41a0a14040a66475a175a1b4a194a953608254714051ba60))).map Grid.toRows)
private def box30498_8_gram25_run32 : Option (Grid 12) := box30498_8_gram25_run32Rows.map Grid.ofRows
private theorem box30498_8_gram25_run32_eq : (box30498_8_gram25_run0.bind (run row30498Orientation.signs 12 0x41a0a14040a66475a175a1b4a194a953608254714051ba60)) = box30498_8_gram25_run32 := by decide +kernel

private theorem box30498_8_gram25_run : box30498_8_gram24_left.bind (run row30498Orientation.signs 44 0x41a0a14040a66475a175a1b4a194a953608254714051ba6053a895b75497b175917571b47562b052a320712095b732a7b49765a2a382a0826072b76265a082a032a0215050a8b2a6b2a576a275a270a250a2a382a082a072) = box30498_8_gram25_run32 :=
  run_from_eq row30498Orientation.signs 32 12 0x41a0a14040a66475a175a1b4a194a953608254714051ba6053a895b75497b175917571b47562b052a320712095b732a7b49765a2a382a0826072b76265a082a032a0215050a8b2a6b2a576a275a270a250a2a382a082a072 box30498_8_gram25_run0_eq (box30498_8_gram25_run32_eq)

def box30498_8_gram25 : Tree 12 := .close 44 0x41a0a14040a66475a175a1b4a194a953608254714051ba6053a895b75497b175917571b47562b052a320712095b732a7b49765a2a382a0826072b76265a082a032a0215050a8b2a6b2a576a275a270a250a2a382a082a072
private theorem box30498_8_gram25_checked : box30498_8_gram25.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram25_run (by decide +kernel)

private def box30498_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram24_right.bind (run row30498Orientation.signs 32 0x50a44051504154a0549774a540a55471405150417120549740a674a564752175547171a5a1947194405171205497a97591752150a120712095b750a2a08260826072b7627562215082a5b26576a265a270a250a2a072))).map Grid.toRows)
private def box30498_8_gram26_run0 : Option (Grid 12) := box30498_8_gram26_run0Rows.map Grid.ofRows
private theorem box30498_8_gram26_run0_eq : (box30498_8_gram24_right.bind (run row30498Orientation.signs 32 0x50a44051504154a0549774a540a55471405150417120549740a674a564752175547171a5a1947194405171205497a97591752150a120712095b750a2a08260826072b7627562215082a5b26576a265a270a250a2a072)) = box30498_8_gram26_run0 := by decide +kernel

private def box30498_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram26_run0.bind (run row30498Orientation.signs 11 0x50a44051504154a0549774a540a55471405150417120))).map Grid.toRows)
private def box30498_8_gram26_run32 : Option (Grid 12) := box30498_8_gram26_run32Rows.map Grid.ofRows
private theorem box30498_8_gram26_run32_eq : (box30498_8_gram26_run0.bind (run row30498Orientation.signs 11 0x50a44051504154a0549774a540a55471405150417120)) = box30498_8_gram26_run32 := by decide +kernel

private theorem box30498_8_gram26_run : box30498_8_gram24_right.bind (run row30498Orientation.signs 43 0x50a44051504154a0549774a540a55471405150417120549740a674a564752175547171a5a1947194405171205497a97591752150a120712095b750a2a08260826072b7627562215082a5b26576a265a270a250a2a072) = box30498_8_gram26_run32 :=
  run_from_eq row30498Orientation.signs 32 11 0x50a44051504154a0549774a540a55471405150417120549740a674a564752175547171a5a1947194405171205497a97591752150a120712095b750a2a08260826072b7627562215082a5b26576a265a270a250a2a072 box30498_8_gram26_run0_eq (box30498_8_gram26_run32_eq)

def box30498_8_gram26 : Tree 12 := .close 43 0x50a44051504154a0549774a540a55471405150417120549740a674a564752175547171a5a1947194405171205497a97591752150a120712095b750a2a08260826072b7627562215082a5b26576a265a270a250a2a072
private theorem box30498_8_gram26_checked : box30498_8_gram26.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram26_run (by decide +kernel)

def box30498_8_gram24 : Tree 12 := .split 4 0x65a050a8b7a5b2a5 2 10 (-103116809605574) box30498_8_gram25 box30498_8_gram26
private theorem box30498_8_gram24_checked : box30498_8_gram24.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram24_run box30498_8_gram24_left_eq box30498_8_gram24_right_eq box30498_8_gram25_checked box30498_8_gram26_checked

private def box30498_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram23_right.bind (run row30498Orientation.signs 3 0xb052b7a5b2a5))).map Grid.toRows)
private def box30498_8_gram27_run0 : Option (Grid 12) := box30498_8_gram27_run0Rows.map Grid.ofRows
private theorem box30498_8_gram27_run0_eq : (box30498_8_gram23_right.bind (run row30498Orientation.signs 3 0xb052b7a5b2a5)) = box30498_8_gram27_run0 := by decide +kernel

private theorem box30498_8_gram27_run : box30498_8_gram23_right.bind (run row30498Orientation.signs 3 0xb052b7a5b2a5) = box30498_8_gram27_run0 :=
  box30498_8_gram27_run0_eq

private def box30498_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram27_run0 0 0 2 10 (-103116809605574) false).map Grid.toRows)
private def box30498_8_gram27_left : Option (Grid 12) := box30498_8_gram27_leftRows.map Grid.ofRows
private theorem box30498_8_gram27_left_eq : splitChild? row30498Orientation.signs box30498_8_gram27_run0 0 0 2 10 (-103116809605574) false = box30498_8_gram27_left := by decide +kernel

private def box30498_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram27_run0 0 0 2 10 (-103116809605574) true).map Grid.toRows)
private def box30498_8_gram27_right : Option (Grid 12) := box30498_8_gram27_rightRows.map Grid.ofRows
private theorem box30498_8_gram27_right_eq : splitChild? row30498Orientation.signs box30498_8_gram27_run0 0 0 2 10 (-103116809605574) true = box30498_8_gram27_right := by decide +kernel

private def box30498_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram27_left.bind (run row30498Orientation.signs 32 0x10a8a1b581b5b8a581a5a1b4b1a4a194a953b471a1b0ba60a320712074ba53a895b791b732a7b497a3826072b862b762b05271b032a0ba602150a320712050a832a7b2a6b2a5b0a5215376a2b0a280a270a250a2a382a082a072ba6282a032a0))).map Grid.toRows)
private def box30498_8_gram28_run0 : Option (Grid 12) := box30498_8_gram28_run0Rows.map Grid.ofRows
private theorem box30498_8_gram28_run0_eq : (box30498_8_gram27_left.bind (run row30498Orientation.signs 32 0x10a8a1b581b5b8a581a5a1b4b1a4a194a953b471a1b0ba60a320712074ba53a895b791b732a7b497a3826072b862b762b05271b032a0ba602150a320712050a832a7b2a6b2a5b0a5215376a2b0a280a270a250a2a382a082a072ba6282a032a0)) = box30498_8_gram28_run0 := by decide +kernel

private def box30498_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram28_run0.bind (run row30498Orientation.signs 16 0x10a8a1b581b5b8a581a5a1b4b1a4a194a953b471a1b0ba60a320712074ba53a8))).map Grid.toRows)
private def box30498_8_gram28_run32 : Option (Grid 12) := box30498_8_gram28_run32Rows.map Grid.ofRows
private theorem box30498_8_gram28_run32_eq : (box30498_8_gram28_run0.bind (run row30498Orientation.signs 16 0x10a8a1b581b5b8a581a5a1b4b1a4a194a953b471a1b0ba60a320712074ba53a8)) = box30498_8_gram28_run32 := by decide +kernel

private theorem box30498_8_gram28_run : box30498_8_gram27_left.bind (run row30498Orientation.signs 48 0x10a8a1b581b5b8a581a5a1b4b1a4a194a953b471a1b0ba60a320712074ba53a895b791b732a7b497a3826072b862b762b05271b032a0ba602150a320712050a832a7b2a6b2a5b0a5215376a2b0a280a270a250a2a382a082a072ba6282a032a0) = box30498_8_gram28_run32 :=
  run_from_eq row30498Orientation.signs 32 16 0x10a8a1b581b5b8a581a5a1b4b1a4a194a953b471a1b0ba60a320712074ba53a895b791b732a7b497a3826072b862b762b05271b032a0ba602150a320712050a832a7b2a6b2a5b0a5215376a2b0a280a270a250a2a382a082a072ba6282a032a0 box30498_8_gram28_run0_eq (box30498_8_gram28_run32_eq)

def box30498_8_gram28 : Tree 12 := .close 48 0x10a8a1b581b5b8a581a5a1b4b1a4a194a953b471a1b0ba60a320712074ba53a895b791b732a7b497a3826072b862b762b05271b032a0ba602150a320712050a832a7b2a6b2a5b0a5215376a2b0a280a270a250a2a382a082a072ba6282a032a0
private theorem box30498_8_gram28_checked : box30498_8_gram28.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram28_run (by decide +kernel)

private def box30498_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram27_right.bind (run row30498Orientation.signs 11 0xba60b86095b76072b7628762b05250a876a250a2a072))).map Grid.toRows)
private def box30498_8_gram29_run0 : Option (Grid 12) := box30498_8_gram29_run0Rows.map Grid.ofRows
private theorem box30498_8_gram29_run0_eq : (box30498_8_gram27_right.bind (run row30498Orientation.signs 11 0xba60b86095b76072b7628762b05250a876a250a2a072)) = box30498_8_gram29_run0 := by decide +kernel

private theorem box30498_8_gram29_run : box30498_8_gram27_right.bind (run row30498Orientation.signs 11 0xba60b86095b76072b7628762b05250a876a250a2a072) = box30498_8_gram29_run0 :=
  box30498_8_gram29_run0_eq

private def box30498_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram29_run0 0 0 5 10 (89879856007919) false).map Grid.toRows)
private def box30498_8_gram29_left : Option (Grid 12) := box30498_8_gram29_leftRows.map Grid.ofRows
private theorem box30498_8_gram29_left_eq : splitChild? row30498Orientation.signs box30498_8_gram29_run0 0 0 5 10 (89879856007919) false = box30498_8_gram29_left := by decide +kernel

private def box30498_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_8_gram29_run0 0 0 5 10 (89879856007919) true).map Grid.toRows)
private def box30498_8_gram29_right : Option (Grid 12) := box30498_8_gram29_rightRows.map Grid.ofRows
private theorem box30498_8_gram29_right_eq : splitChild? row30498Orientation.signs box30498_8_gram29_run0 0 0 5 10 (89879856007919) true = box30498_8_gram29_right := by decide +kernel

private def box30498_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram29_left.bind (run row30498Orientation.signs 32 0x20757594978370a2a052984254715041712095ba92bab2a992a7549792b640a697a584a574a5b2a571a5a954a15470a2a0526052504154a042a0ba602150712042a640a6b065b0a470a2b052a05240515041b4a064a0549740a6a975b475647554714051ba607120541040ba95b7b497549787a570a2a0826082b7627562b0524051215050a895b75497b7a5b2a582a575a265a265a0))).map Grid.toRows)
private def box30498_8_gram30_run0 : Option (Grid 12) := box30498_8_gram30_run0Rows.map Grid.ofRows
private theorem box30498_8_gram30_run0_eq : (box30498_8_gram29_left.bind (run row30498Orientation.signs 32 0x20757594978370a2a052984254715041712095ba92bab2a992a7549792b640a697a584a574a5b2a571a5a954a15470a2a0526052504154a042a0ba602150712042a640a6b065b0a470a2b052a05240515041b4a064a0549740a6a975b475647554714051ba607120541040ba95b7b497549787a570a2a0826082b7627562b0524051215050a895b75497b7a5b2a582a575a265a265a0)) = box30498_8_gram30_run0 := by decide +kernel

private def box30498_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram30_run0.bind (run row30498Orientation.signs 32 0x20757594978370a2a052984254715041712095ba92bab2a992a7549792b640a697a584a574a5b2a571a5a954a15470a2a0526052504154a042a0ba602150712042a640a6b065b0a470a2b052a05240515041b4a064a0))).map Grid.toRows)
private def box30498_8_gram30_run32 : Option (Grid 12) := box30498_8_gram30_run32Rows.map Grid.ofRows
private theorem box30498_8_gram30_run32_eq : (box30498_8_gram30_run0.bind (run row30498Orientation.signs 32 0x20757594978370a2a052984254715041712095ba92bab2a992a7549792b640a697a584a574a5b2a571a5a954a15470a2a0526052504154a042a0ba602150712042a640a6b065b0a470a2b052a05240515041b4a064a0)) = box30498_8_gram30_run32 := by decide +kernel

private def box30498_8_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram30_run32.bind (run row30498Orientation.signs 11 0x20757594978370a2a052984254715041712095ba92ba))).map Grid.toRows)
private def box30498_8_gram30_run64 : Option (Grid 12) := box30498_8_gram30_run64Rows.map Grid.ofRows
private theorem box30498_8_gram30_run64_eq : (box30498_8_gram30_run32.bind (run row30498Orientation.signs 11 0x20757594978370a2a052984254715041712095ba92ba)) = box30498_8_gram30_run64 := by decide +kernel

private theorem box30498_8_gram30_run : box30498_8_gram29_left.bind (run row30498Orientation.signs 75 0x20757594978370a2a052984254715041712095ba92bab2a992a7549792b640a697a584a574a5b2a571a5a954a15470a2a0526052504154a042a0ba602150712042a640a6b065b0a470a2b052a05240515041b4a064a0549740a6a975b475647554714051ba607120541040ba95b7b497549787a570a2a0826082b7627562b0524051215050a895b75497b7a5b2a582a575a265a265a0) = box30498_8_gram30_run64 :=
  run_from_eq row30498Orientation.signs 32 43 0x20757594978370a2a052984254715041712095ba92bab2a992a7549792b640a697a584a574a5b2a571a5a954a15470a2a0526052504154a042a0ba602150712042a640a6b065b0a470a2b052a05240515041b4a064a0549740a6a975b475647554714051ba607120541040ba95b7b497549787a570a2a0826082b7627562b0524051215050a895b75497b7a5b2a582a575a265a265a0 box30498_8_gram30_run0_eq (run_from_eq row30498Orientation.signs 32 11 0x20757594978370a2a052984254715041712095ba92bab2a992a7549792b640a697a584a574a5b2a571a5a954a15470a2a0526052504154a042a0ba602150712042a640a6b065b0a470a2b052a05240515041b4a064a0 box30498_8_gram30_run32_eq (box30498_8_gram30_run64_eq))

def box30498_8_gram30 : Tree 12 := .close 75 0x20757594978370a2a052984254715041712095ba92bab2a992a7549792b640a697a584a574a5b2a571a5a954a15470a2a0526052504154a042a0ba602150712042a640a6b065b0a470a2b052a05240515041b4a064a0549740a6a975b475647554714051ba607120541040ba95b7b497549787a570a2a0826082b7627562b0524051215050a895b75497b7a5b2a582a575a265a265a0
private theorem box30498_8_gram30_checked : box30498_8_gram30.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box30498_8_gram30_run (by decide +kernel)

private def box30498_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram29_right.bind (run row30498Orientation.signs 32 0x9754978374a298428742754284a042a07450541092ba95b792a740a687b5a954a052605275424051504164a0541092b640a684a542a5647554a240515041541054ba42a640a6b4a56475a0826082541040a682b5b8a5647580734051ba60541040ba95b754b7b497b762b0524051ba6050a8b7a587a5b2a5b0a5a97565a250a2))).map Grid.toRows)
private def box30498_8_gram31_run0 : Option (Grid 12) := box30498_8_gram31_run0Rows.map Grid.ofRows
private theorem box30498_8_gram31_run0_eq : (box30498_8_gram29_right.bind (run row30498Orientation.signs 32 0x9754978374a298428742754284a042a07450541092ba95b792a740a687b5a954a052605275424051504164a0541092b640a684a542a5647554a240515041541054ba42a640a6b4a56475a0826082541040a682b5b8a5647580734051ba60541040ba95b754b7b497b762b0524051ba6050a8b7a587a5b2a5b0a5a97565a250a2)) = box30498_8_gram31_run0 := by decide +kernel

private def box30498_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_8_gram31_run0.bind (run row30498Orientation.signs 32 0x9754978374a298428742754284a042a07450541092ba95b792a740a687b5a954a052605275424051504164a0541092b640a684a542a5647554a2405150415410))).map Grid.toRows)
private def box30498_8_gram31_run32 : Option (Grid 12) := box30498_8_gram31_run32Rows.map Grid.ofRows
private theorem box30498_8_gram31_run32_eq : (box30498_8_gram31_run0.bind (run row30498Orientation.signs 32 0x9754978374a298428742754284a042a07450541092ba95b792a740a687b5a954a052605275424051504164a0541092b640a684a542a5647554a2405150415410)) = box30498_8_gram31_run32 := by decide +kernel

private theorem box30498_8_gram31_run : box30498_8_gram29_right.bind (run row30498Orientation.signs 64 0x9754978374a298428742754284a042a07450541092ba95b792a740a687b5a954a052605275424051504164a0541092b640a684a542a5647554a240515041541054ba42a640a6b4a56475a0826082541040a682b5b8a5647580734051ba60541040ba95b754b7b497b762b0524051ba6050a8b7a587a5b2a5b0a5a97565a250a2) = box30498_8_gram31_run32 :=
  run_from_eq row30498Orientation.signs 32 32 0x9754978374a298428742754284a042a07450541092ba95b792a740a687b5a954a052605275424051504164a0541092b640a684a542a5647554a240515041541054ba42a640a6b4a56475a0826082541040a682b5b8a5647580734051ba60541040ba95b754b7b497b762b0524051ba6050a8b7a587a5b2a5b0a5a97565a250a2 box30498_8_gram31_run0_eq (box30498_8_gram31_run32_eq)

def box30498_8_gram31 : Tree 12 := .close 64 0x9754978374a298428742754284a042a07450541092ba95b792a740a687b5a954a052605275424051504164a0541092b640a684a542a5647554a240515041541054ba42a640a6b4a56475a0826082541040a682b5b8a5647580734051ba60541040ba95b754b7b497b762b0524051ba6050a8b7a587a5b2a5b0a5a97565a250a2
private theorem box30498_8_gram31_checked : box30498_8_gram31.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box30498_8_gram31_run (by decide +kernel)

def box30498_8_gram29 : Tree 12 := .split 11 0xba60b86095b76072b7628762b05250a876a250a2a072 5 10 (89879856007919) box30498_8_gram30 box30498_8_gram31
private theorem box30498_8_gram29_checked : box30498_8_gram29.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram29_run box30498_8_gram29_left_eq box30498_8_gram29_right_eq box30498_8_gram30_checked box30498_8_gram31_checked

def box30498_8_gram27 : Tree 12 := .split 3 0xb052b7a5b2a5 2 10 (-103116809605574) box30498_8_gram28 box30498_8_gram29
private theorem box30498_8_gram27_checked : box30498_8_gram27.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box30498_8_gram27_run box30498_8_gram27_left_eq box30498_8_gram27_right_eq box30498_8_gram28_checked box30498_8_gram29_checked

def box30498_8_gram23 : Tree 12 := .split 9 0xa38232a0a072607270a676a2a382a082a072 5 10 (80215738635087) box30498_8_gram24 box30498_8_gram27
theorem box30498_8_gram23_checked : box30498_8_gram23.checkToFrom row30498Orientation.signs (fun _ => false) box30498_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box30498_8_gram23_run box30498_8_gram23_left_eq box30498_8_gram23_right_eq box30498_8_gram24_checked box30498_8_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
